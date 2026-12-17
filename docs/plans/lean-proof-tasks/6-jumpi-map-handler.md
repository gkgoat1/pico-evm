# Use the jump map in the ordered JUMPI handler

## 1. Where this task sits

Phase 6 Handler equivalence — connect the ordered operand pops to the map-backed jump helper. Stream construction and helper stack traffic remain separate.

## 2. What the developer needs to know

- `ThumbJumpStack.lean` — which paths call target validation and which return directly?
- `ThumbJump.lean` — what lets the map-backed helper recover the byte-mode result?
- `ThumbPop.lean` — which word reads survive both pops?

## 3. The workflow

1. Share the ordered body between the two jump helpers.
2. Carry the readable null map and frame words across the operand copies and height stores.
3. Prove the map-backed handler specializes to the byte-mode handler.
4. Run `scripts/check-lean-proofs.sh` and commit.

## 4. The test cases

| Case | Expected |
| --- | --- |
| Short stack or zero condition | Do not consult the jump map. |
| Valid taken branch, protected null map | Produce the prior byte-mode result, including its memory writes. |
