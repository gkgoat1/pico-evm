# Compose the ordered byte-mode JUMPI body

## 1. Where this task sits

Phase 6 Handler equivalence — connect `pop2`, the condition scan, and jump validation through their frame reads. This starts at handler entry, assumes a null jump map, and projects out helper stack traffic.

## 2. What the developer needs to know

- `ThumbJumpStack.lean` — `byteJumpiWithPopReloads` supplies the memory after both pops.
- `ThumbJump.lean` — `takeJumpFromFrame_eq` checks length and bitmap loads and recovers the saved target.
- `ThumbPop.lean` — `pop2Store_preserves_word` carries unaffected frame reads across the pops.

## 3. The workflow

1. Use the frame-backed validation only on the taken branch.
2. Prove that frame separation preserves the validation inputs after the pops.
3. Compare the result, including its writes, with the resolved-input body.
4. Run `scripts/check-lean-proofs.sh` and commit.

## 4. The test cases

| Case | Expected |
| --- | --- |
| Short stack or zero condition | Do not read validation fields. |
| Taken branch | Validate using the post-pop frame reads. |
