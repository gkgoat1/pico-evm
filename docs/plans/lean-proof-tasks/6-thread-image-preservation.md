# Preserve an installed threaded image

## 1. Where this task sits

Phase 6 Handler equivalence. Transfer the contiguous image relation across byte-memory updates that leave the image interval unchanged.

## 2. What the developer needs to know

- `ThreadImage.lean` — what bounds cover the stream and map reads?
- `ThumbMemory.lean` — which bytes does a readable word observe?
- Run `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Bound all four bytes of each image read using `image_addresses`.
2. Transfer the stream and map reads across equal bytes in the interval.
3. Add the theorem to the axiom audit and commit.

## 4. The test cases

| Case | Expected |
| --- | --- |
| A store ends immediately before the image | Both stream and map still match. |
| A store starts at the exclusive image end | Both stream and map still match. |
