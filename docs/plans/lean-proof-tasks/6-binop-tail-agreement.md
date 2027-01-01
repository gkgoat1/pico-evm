# Task: agreement of the two `evm_binop` tail models

## Why this is a bug check, not just a proof

The same `evm.S` block is projected twice, in two modules that never referenced
each other:

- `ThumbAddExit.tail` — the full register effects the ADD handler needs.
- `ThumbBinop.route` — a status router.

Two independent models of one firmware block is a divergence risk: if they
disagree, at least one is wrong about the firmware, and a handler proof built on
the wrong one proves the wrong thing. This task closes that risk by proving they
select the same branch and the same control transfer.

## Firmware (`evm.S:800`, tail of `evm_binop`)

```asm
    pop {r0, r1}
    ldr r0, =evm_succ
    ldr r0, [r0]
    bx r0
1:  mov r3, r0
    pop {r0, r1}
    mov r0, r3
    ldr r1, =evm_halt+1
    bx r1
```

## Result: they agree

`EvmRef/Verification/ThumbBinopTail.lean`, axiom-gated:

| Theorem | Content |
| --- | --- |
| `tail_success_value` | the concrete state `tail` produces on the success branch |
| `tail_error_value` | the concrete state `tail` produces on the error branch |
| `tail_route_isSome` | both models agree on whether the tail succeeds |
| `tail_route_continue` | on success both reach `sp + 8` with `pc` at the same masked target |
| `tail_route_halt` | on error both reach `sp + 8` with the same masked halt address |

No divergence found. The two models differ only in scope: `route` omits the
`pop` reads and the flag/register updates, which `tail` models because the ADD
handler needs them. That is a difference in what they state, not a disagreement
about the firmware.

## What went wrong while proving this

Two mistakes worth recording, because both are easy to repeat:

1. **`simp only [Bind.bind, Option.bind]` is load-bearing.** After `cases` on a
   do-notation read, the goal keeps an unreduced `Option.bind` lambda wrapping
   the `ite`, so `rw [ite_eq_left ...]` cannot find the pattern. The
   `Bind.bind`/`Option.bind` simp call is what beta-reduces it. Lean's
   `linter.unusedSimpArgs` flags those arguments as unused — it does not model
   that reduction — so acting on the warning broke the proof. The file now
   disables that lint locally with a comment explaining why, rather than
   deleting working steps.
2. **`cases` substitutes the scrutinee.** `cases h : mem haltLiteral` replaces
   occurrences in the goal, so a hypothesis `h` about `mem haltLiteral` becomes
   `some t = some t` and must be closed with `rfl`, not `exact h`.

## Not proven

- The flag values and `r0`/`r1` contents on the route path: `route` does not
  model registers, so agreement is stated on branch selection and `pc`.
- The `bx` transfers themselves.

## Verification

```text
EvmRef: 1868 jobs
MpcRef: 1858 jobs
```

Axioms: `propext`, `Quot.sound` (plus `Classical.choice` for the two theorems
that destructure an `Option` hypothesis).

## Note on the stale diagnostics

Lens reported `ThumbMemory.load_storeWord_outside` as an unknown identifier and
`entrySave_fn` as unsolved for several turns. Both are stale: the lemma exists
at `ThumbMemory.lean:75` and both modules rebuild clean after deleting their
oleans (1848 jobs, success). Those two findings are recorded as false positives
so they stop masking real errors; the Lean build remains the authority.