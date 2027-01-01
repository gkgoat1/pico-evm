# Recover the validated byte target from the bitmap

## 1. Where this task sits

Phase 6 Handler equivalence. Show that a successful ordered validation returned the fitted target and that the post-save bitmap admits it.

## 2. What the developer needs to know

- `ThumbJump.lean` — which conditions must hold before the saved target is reloaded?
- Run `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Read the destination-check and stream-entry proofs.
2. Prove the claim at the named cutpoint.
3. Add the theorem to the axiom audit and commit.

## 4. The test cases

Oversized and unmarked targets cannot produce success.
