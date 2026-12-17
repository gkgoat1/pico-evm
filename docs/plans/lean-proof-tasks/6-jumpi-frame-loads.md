# Resolve the byte-mode JUMPI frame inputs

## 1. Where this task sits

Phase 6 Handler equivalence — connect the JUMPI projection to aligned loads of the frame fields used by `pop2` and jump checking. The model takes a snapshot of those fields; it does not prove the intervening writes or helper ABI.

## 2. What the developer needs to know

- `evm.S` — byte length, stack base and height, bitmap pointer, and scratch pointer are at offsets 4, 28, 36, 40, and 48.
- `ThumbMemory.lean` — the aligned word view reads from the same little-endian byte memory as the operand copies.
- `ThumbJumpStack.lean` — `byteJumpiStack_agrees` and `byteJumpiStack_underflow` compare the loaded-input projection with Rust.

## 3. The workflow

1. Define the frame snapshot and its load rule.
2. Feed the snapshot into the stack and branch projection.
3. Check a valid frame and a missing readable field.
4. Audit the new theorems with `scripts/check-lean-proofs.sh`.

## 4. The test cases

| Case | Expected |
| --- | --- |
| All five fields available | The projection uses the values read from the documented offsets. |
| Missing readable field | Snapshot construction returns `none`. |
| Empty or singleton stack | With the snapshot supplied, the projected outcome still agrees on underflow. |
