# Task: the `evm_binop` wrapper

## Goal

Both the ADD and MUL projections start *after* `evm_binop`'s entry
`push {r0, lr}` and stop before its status routing. Nothing modeled either end,
so the handler proofs could not be placed inside the handler that actually runs
them. This task supplies the wrapper frame and the routing.

## Firmware (`evm.S:800`)

```asm
evm_binop:
    push {r0, lr}      @ save fn and LR
    bl pop2
    cmp r0, #0
    bne 1f             @ pop failed: keep status
    ldr r3, [sp]
    ldr r0, [r4, #48]
    mov r1, r0
    mov r2, r0
    adds r2, #32
    blx r3
    ldr r0, [r4, #48]
    bl push_word
    cmp r0, #0
    bne 1f
    pop {r0, r1}
    ldr r0, =evm_succ
    ldr r0, [r0]
    bx r0
1:  mov r3, r0
    pop {r0, r1}
    mov r0, r3
    ldr r1, =evm_halt+1
    bx r1
    .ltorg
```

Two details the model now fixes explicitly:

- The arithmetic function takes `(dst, top, second)` and the wrapper derives all
  three from **one** frame read at offset 48. `operandAddresses_eq` records that
  the operands are therefore exactly 32 bytes apart.
- On the error branch the wrapper saves the status in `r3` across
  `pop {r0, r1}` and restores it, so `evm_halt` receives the original status, not
  the popped `r0`.

## Delivered

`EvmRef/Verification/ThumbBinop.lean`, axiom-gated:

| Theorem | Content |
| --- | --- |
| `entrySave_fn` / `entrySave_lr` | after `push {r0, lr}`, the function pointer and return address are readable at the wrapper SP |
| `popPair_saved` | `pop {r0, r1}` recovers exactly the two saved words and raises SP by 8 |
| `operandAddresses_eq` | both operand addresses come from one frame read and differ by exactly 32 |
| `route_error` | a nonzero status is preserved and the continuation slot is not consulted |
| `route_error_halt` | a tagged halt entry routes the status to the halt handler |
| `route_success` | a zero status follows `evm_succ` to the tagged continuation |
| `route_success_untagged` | an untagged continuation entry routes nowhere |
| `finish_success` | a body reporting status 0 routes to the tagged continuation |
| `finish_error` | a failing body routes its original status to the halt entry |
| `wrapper_order` | save, then body, then route; routing reads the word view of the body's byte memory |

Also added `ThumbMemory.load_storeWord_outside`, the missing fact that a word
store does not disturb a load from a disjoint address. `load_store_same` existed
but its complement did not, which the entry-save proof needed.

## Fixes made while proving

- `BodyOutcome.mem` is byte memory (`Word → BitVec 8`) while the routing works
  over word memory (`Word → Option Word`). The composition must lift through
  `ThumbMemory.wordView body.mem readable`; passing `body.mem` directly is a type
  error. `wrapper_order` states this explicitly.
- `aligned` is an `abbrev` for `Prop` (`addr.toNat % 4 = 0`), not a decidable
  predicate, so `simp` cannot rewrite `if aligned slot then ...` from a
  hypothesis. The routing proofs must use `rw [ite_eq_left ha]` explicitly
  after the `simp only`. Putting `ha` in the `simp` set does nothing.
- First draft of `entrySave_reads` went through `wordView`, which needs
  decidability for the trait side conditions and produced a `Prop`-in-`Type`
  error at `rw`. Stating the entry facts over `ThumbMemory.load` directly
  avoids `wordView` entirely and is simpler; `wordView` is only needed where the
  handlers already use it.
- The `route_error` match-vs-do mismatch needed `cases mem haltLiteral <;> rfl`
  after the `ite` split, since `rfl` alone cannot see through the bind.

## Not proven

- The `pop2`, arithmetic, and `push_word` calls themselves. Those are separate
  modules; this wrapper composes them by contract.
- That a handler body actually produces the `status` field it reports. `finish`
  consumes the body proof's conclusion; it does not establish it.
- The `blx r3` register effects and the `bx` transfers.
- Instruction-level decoding of the wrapper body.

## Verification

```text
EvmRef: 1867 jobs
MpcRef: 1858 jobs
```

All eight theorems depend only on `propext`, `Quot.sound`, and (for
`pushWord_copies_at`-style reuse) `Classical.choice`. `scripts/check-thumb-stop.sh`
already anchors the whole `evm_binop` body verbatim, so the model is checked
against the real source rather than a paraphrase.