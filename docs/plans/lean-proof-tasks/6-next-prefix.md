# Model the nonpaged NEXT prefix

## 1. Where this task sits

Phase 6 Handler equivalence. Cover the counter store, PC and length reads, and bounds decision before the existing NEXT tail.

## 2. What the developer needs to know

- `evm.S` at `evm_next` and `evm_ensure_pc` — what changes when paging is off?
- Resolved literals and memory permissions remain premises.
- Run `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Identify the cutpoint and its memory reads.
2. Prove the composition with the existing tail.
3. Add the theorem to the axiom audit and commit.

## 4. The test cases

In bounds, dispatch with the updated counter. At EOF, do not read the stream word.
