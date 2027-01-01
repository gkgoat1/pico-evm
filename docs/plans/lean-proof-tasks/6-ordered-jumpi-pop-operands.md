# Verify ordered JUMPI operand copies

## 1. Where this task sits

Phase 6 Handler equivalence. Derive two successful pops and the copied destination and condition from the entry frame and live stack.

## 2. What the developer needs to know

- `ThumbPop.lean` — which writes separate the ordered and plain pop results?
- Assume resolved reads and an explicit non-wrapping frame layout. The helper ABI remains separate.
- Run `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Read the frame-backed and value-backed pop models.
2. Prove the result at the post-pop or validation cutpoint.
3. Add the theorem to the axiom audit and commit.

## 4. The test cases

With two operands, both scratch words match the entry stack even after the height store.
