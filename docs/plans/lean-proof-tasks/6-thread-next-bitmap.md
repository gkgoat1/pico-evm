# Connect threaded NEXT to bitmap validation

## 1. Where this task sits

Phase 6 Handler equivalence. Replace the independent destination-membership assumption with the ordered validation result and the post-save bitmap relation.

## 2. What the developer needs to know

- `ThreadImage.lean` — what supplies the entry and tagged handler word?
- Run `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Read the destination-check and stream-entry proofs.
2. Prove the claim at the named cutpoint.
3. Add the theorem to the axiom audit and commit.

## 4. The test cases

A successful taken jump into a matching image selects JUMPDEST.
