# Preserve validation inputs across ordered pops

## 1. Where this task sits

Phase 6 Handler equivalence. Carry the scratch, length, bitmap pointer and bitmap into the validation step.

## 2. What the developer needs to know

- `ThumbJumpStack.lean` — which frame reads are needed after the copies?
- Assume resolved reads and an explicit non-wrapping frame layout. The helper ABI remains separate.
- Run `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Read the frame-backed and value-backed pop models.
2. Prove the result at the post-pop or validation cutpoint.
3. Add the theorem to the axiom audit and commit.

## 4. The test cases

Disjoint frame reads and bitmap bytes survive both operand copies and height stores.
