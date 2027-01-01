# Task: the shared `push_word` helper contract

## Goal

Both `evm_binop` ADD and MUL end by calling `push_word` (`evm.S:119`). The
ordered handler proofs already assume `ThumbAddMemory.pushFromFrame`, but nothing
connected that model to the helper the firmware actually runs. This task states
the helper's effect contract over byte memory and shows the ordered form is the
same function, so ADD and MUL discharge one seam instead of two.

## Firmware

```asm
FN push_word
    PRO
    mov r6, r4          @ frame
    mov r5, r0          @ source word
    ldr r0, [r6, #36]   @ height
    ldr r1, [r6, #32]   @ capacity
    cmp r0, r1
    bhs 1f              @ full: status 4, no writes
    ldr r1, [r6, #28]   @ base
    lsls r2, r0, #5
    adds r1, r1, r2     @ dst = base + (height << 5)
    mov r0, r1
    mov r1, r5
    movs r2, #32
    bl evm_memcpy
    ldr r0, [r6, #36]   @ re-read height
    adds r0, #1
    str r0, [r6, #36]
    movs r0, #0
    b 2f
1:  movs r0, #4
2:  EPI
```

The capacity test is `cmp r0, r1; bhs` with `height` in `r0` and `cap` in `r1`,
so the branch is taken when `cap <= height` — a full stack. Offsets 36, 32, and
28 are the height, capacity, and base frame words.

## Delivered

`EvmRef/Verification/ThumbPushWord.lean`, axiom-gated:

| Theorem | Content |
| --- | --- |
| `pushWordView_eq_pushFromFrame` | the `wordView` form is definitionally `ThumbAddMemory.pushFromFrame`, so the ordered ADD/MUL premise is this helper |
| `pushWord_reads` | the helper decides on the height and capacity words before any write |
| `pushWord_full` | a full stack returns status 4 with memory unchanged |
| `pushWord_success` | with room, the result is the 32-byte copy into `base + 32*height` plus the incremented height store |
| `pushWord_copies_at` | on success the source bytes sit in the slot the stack relation expects, given slot/source and slot/height disjointness |
| `pushWord_height` | the result reports `height + 1` |

## Fixes made while proving

- The `wordView` form originally took `src : Nat`, but `pushFromFrame` takes a
  `Word`. The two do-blocks then differed in `↑src` versus `src.toNat` and did
  not close. Taking `src : Word` fixes it and matches the ABI, where the source
  is the caller's `r0`.
- `pushWord_copies_at` first stated only the memory equation, so its four frame
  hypotheses were unused and Lean flagged them. It now quantifies over the
  helper's actual output `∃ r, pushWord mem frame src = some r ∧ ...`, which uses
  every premise.
- The height store is *not* automatically disjoint from the slot. An early
  attempt discharged it with a bogus `Nat.mod_lt` on `height + 1` (a `Word`,
  which does not even typecheck as a `Nat` bound). The theorem now carries an
  explicit slot/height disjointness premise.

## Not proven

- The callee's own `PRO`/`EPI` saves and the `bx lr` transfer.
- Instruction-level decoding of the `push_word` body.
- That the caller's frame layout satisfies the disjointness premises; each
  handler must discharge those from its own frame model.

## Verification

```text
EvmRef: 1866 jobs
MpcRef: 1858 jobs
```

All six theorems depend only on `propext`, `Quot.sound`, and `Classical.choice`.
`scripts/check-thumb-stop.sh` already anchors the `push_word` body verbatim, so
no source anchor was added.