# Model the ADD continuation and halt tail

## Where this task sits

Phase 6 Thumb handler equivalence. Model both words popped by `evm_binop`, the status test and the tagged transfers.

## Read first

- `crates/evm-fw/asm/evm.S` — what does the tail pop and reload?
- `ThumbAddMemory.lean` — what memory and status reach the tail?
- `ThumbReturn.lean` — what does the interpreter epilogue require?

The proof starts after the helper calls. The saved words and resolved literals remain premises.

## Workflow

1. State the transfer result at the named cutpoint.
2. Prove the result without assuming the target's Thumb tag implicitly.
3. Audit with `scripts/check-lean-proofs.sh` and commit.

## Boundary case

An untagged target yields no transfer.
