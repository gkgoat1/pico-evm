# Use the constructed bitmap in the byte-mode JUMPI proof

## 1. Where this task sits

Phase 6 Handler equivalence — remove the assumption that the initial jump bitmap is already correct.
This composes the projected builder and a JUMPI step. Code, frame fields, and addresses remain resolved inputs.

## 2. What the developer needs to know

- `JumpScan.lean` — what region does the projected builder clear and mark?
- `ThumbJumpStack.lean` — which stack and bitmap conditions does the step require?
- `ThumbByteLoop.lean` — which bytes does the clear loop leave untouched?

## 3. The workflow

1. Prove the builder leaves every byte outside the allocated bitmap unchanged.
2. Use disjoint regions to carry the initial live stack across construction.
3. Supply the constructed bitmap to the checked JUMPI step.
4. Run `scripts/check-lean-proofs.sh` and commit.

## 4. The test cases

| Entry condition | Expected |
| --- | --- |
| Bitmap begins with arbitrary bytes | The builder establishes the lookup relation. |
| Bitmap and live stack do not overlap | The constructed bitmap can be used without reestablishing the stack relation. |
| Bitmap and the two scratch slots do not overlap | Operand copies cannot invalidate the lookup relation. |
