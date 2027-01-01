# Use the frame-height stores in byte-mode JUMPI

## 1. Where this task sits

Phase 6 Handler equivalence — compose the height-storing `pop2` model with the byte-mode branch decision after frame loads.

## 2. What the developer needs to know

- `ThumbPop.lean` — `pop2Store_eq` relates interleaved stores and copies to the original pop projection.
- `ThumbJump.lean` — the decision reads the condition, destination, and at most one in-bounds bitmap byte.
- `ThumbMemory.lean` — a word store preserves bytes outside its four-byte range.

## 3. The workflow

1. Prove the decision depends only on the condition, destination, and in-bounds bitmap reads.
2. Use disjointness to preserve the decision across the height stores.
3. Audit the theorem with `scripts/check-lean-proofs.sh`.

## 4. The test cases

| Stack or branch | Expected |
| --- | --- |
| Empty | No height write; underflow is unchanged. |
| Singleton | The height becomes zero and the short-stack decision is unchanged. |
| Two or more words | The height write does not change either branch outcome. |
