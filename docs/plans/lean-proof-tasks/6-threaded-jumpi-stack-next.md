# Connect the live EVM stack to nonpaged threaded dispatch

## 1. Where this task sits

Phase 6 Handler equivalence. Compose the ordered operand and validation proofs with the nonpaged `NEXT` theorem. The initial image relation remains a premise; it need not be re-established after the handler writes.

## 2. What the developer needs to know

- `ThumbJumpStack.lean` — what does the live stack establish about the taken condition and fitted target?
- `ThumbPop.lean` — which addresses can change during the height stores and copies?
- `ThreadImage.lean` — which memory relations are needed by `DONE` and `NEXT`?
- Run `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Derive the ordered pop and validation outcomes from the frame and stack.
2. Transfer the entry image and jump-map pointer across the disjoint writes.
3. Compose `DONE` and nonpaged `NEXT`, then audit the theorem.

## 4. The test cases

A nonzero condition and a fitting JUMPDEST on the live stack lead to that handler, with the height reduced by two and both PCs advanced by `NEXT`.
