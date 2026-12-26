# Connect the full MUL loop to byte memory

## Where this task sits

Phase 6 Thumb handler equivalence. Prove that scratch clearing and the descending operand reads produce the verified 64-byte product.

## Read first

- `ThumbMulMemory.lean` — what does the ripple preserve?
- `ThumbMul.lean` — how do the checked rows assemble the word product?
- `crates/evm-fw/asm/arith.S` — when does the wrapper write the destination?

## Workflow

1. State the scratch separation and non-wrapping address premises.
2. Prove the byte projection and unchanged-memory result.
3. Run `scripts/check-lean-proofs.sh`.

The seam is successful byte access. Stack allocation, ABI, and the extracted Rust loop remain separate.
