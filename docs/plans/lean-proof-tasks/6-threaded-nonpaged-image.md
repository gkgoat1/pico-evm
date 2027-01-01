# Use the threaded image through nonpaged NEXT

## 1. Where this task sits

Phase 6 Handler equivalence. Supply the routed stream word and byte PC from the existing image and bitmap results.

## 2. What the developer needs to know

- `ThreadImage.lean` — what premises establish the routed byte and stream PCs?
- Resolved literals and memory permissions remain premises.
- Run `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Identify the cutpoint and its memory reads.
2. Prove the composition with the existing tail.
3. Add the theorem to the axiom audit and commit.

## 4. The test cases

A valid taken JUMPI dispatches JUMPDEST in the nonpaged projection.
