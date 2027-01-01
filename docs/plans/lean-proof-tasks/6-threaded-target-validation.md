# Validate and route a threaded jump

## 1. Where this task sits

Phase 6 Handler equivalence. Compose the destination check with the non-null map read.

## 2. What the developer needs to know

- ThumbJump.lean — when do validation and routing each read memory?
- Use a successful post-save validation result and the post-save map words.
- Run `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Read the source above and identify the cutpoint.
2. Prove that routing receives the reloaded target.
3. Audit the resulting theorem and commit.

## 4. The test cases

Zero map entry returns status 6; nonzero entry records the byte PC and supplies the stream PC.
