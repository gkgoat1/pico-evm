# Connect threaded JUMPI DONE to NEXT

## 1. Where this task sits

Phase 6 Handler equivalence. Use the map-backed body and resolved `evm_succ` to enter the nonpaged NEXT prefix.

## 2. What the developer needs to know

- `ThumbJumpStack.lean` — how does DONE select the success continuation?
- Resolved literals and memory permissions remain premises.
- Run `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Identify the cutpoint and its memory reads.
2. Prove the composition with the existing tail.
3. Add the theorem to the axiom audit and commit.

## 4. The test cases

A successful JUMPI keeps the routed stream PC while DONE restores SP and branches to NEXT.
