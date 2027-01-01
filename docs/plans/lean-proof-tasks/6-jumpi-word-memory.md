# Use JUMPI’s byte memory at the return boundary

## 1. Where this task sits

Phase 6 Handler equivalence — link the projected operand copies and `DONE` using one memory.
Frame fields, access permissions, and literal resolution remain premises.

## 2. What the developer needs to know

- `ThumbPop.lean` — which scratch bytes can `pop2` change?
- `ThumbMemory.lean` — which four bytes determine an aligned word read?
- `ThumbJumpStack.lean` — which word reads must survive until continuation or return?

## 3. The workflow

1. Prove that operand copies leave every byte outside the scratch range unchanged.
2. Use that result to carry the initial word reads to `DONE`.
3. Match a halt status write to the aligned four-byte store.
4. Run `scripts/check-lean-proofs.sh` and commit.

## 4. The test cases

| Case | Expected |
| --- | --- |
| Disjoint continuation words | `DONE` uses the initial tagged continuation. |
| Disjoint saved frame on an error | The return restores the saved registers. |
| Read overlaps scratch | The preservation theorem does not apply. |
