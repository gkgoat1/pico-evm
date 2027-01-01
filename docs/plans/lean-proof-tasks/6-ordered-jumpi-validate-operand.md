# Validate the destination copied from the stack

## 1. Where this task sits

Phase 6 Handler equivalence. Compose the ordered operand result with the checked target decoder and destination validator.

## 2. What the developer needs to know

- `JumpScan.lean` — what is needed to turn a fitted JUMPDEST into a successful validation?
- Assume resolved reads and an explicit non-wrapping frame layout. The helper ABI remains separate.
- Run `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Read the frame-backed and value-backed pop models.
2. Prove the result at the post-pop or validation cutpoint.
3. Add the theorem to the axiom audit and commit.

## 4. The test cases

A nonzero condition and a fitted valid destination yield the corresponding saved byte PC.
