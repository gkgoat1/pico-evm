# Verify JUMPI target-word decoding

## 1. Where this task sits

Phase 3 — discharge the target-decoding premise of the checked JUMPI step.

## 2. What the developer needs to know

- `crates/evm-ref/src/lib.rs` decodes a big-endian target with a 32-bit limit.
- `StopRefinement.lean` already proves the bytewise nonzero scan.
- `Guillotine.lean` compares JUMPI against a model with initialized jump destinations.
- The companion `3-jump-agreement.md` records the completed unconditional-JUMP bridge, which reuses this decoder and the same checked jump table.

## 3. The workflow

1. Prove the high-byte check and low-word read of the extracted decoder.
2. Relate both parts to the model's 256-bit word value.
3. Cover oversized words and run the axiom audit.

## 4. The test cases

| Target word | Expected |
| --- | --- |
| Fits in 32 bits | Decode to its numeric value. |
| Has a nonzero high byte | Reject when the branch is taken. |
| Has a nonzero high byte, but the condition is zero | Fall through without decoding. |
