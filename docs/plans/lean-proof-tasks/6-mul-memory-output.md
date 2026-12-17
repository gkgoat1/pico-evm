# Verify the MUL low-word writeback

## Where this task sits

Phase 6 Thumb handler equivalence. Prove that the wrapper reverses the low 32 product bytes into the destination, even when it aliases an operand.

## Read first

- `ThumbMulMemory.lean` — what does the ripple preserve?
- `ThumbMul.lean` — how do the checked rows assemble the word product?
- `crates/evm-fw/asm/arith.S` — when does the wrapper write the destination?

## Workflow

1. State the scratch separation and non-wrapping address premises.
2. Prove the byte projection and unchanged-memory result.
3. Run `scripts/check-lean-proofs.sh`.

The projected writeback now connects to the extracted Rust word operation through
`ThumbMulMemory.lowMem_reference` and the exact destination-byte theorem. The
remaining seam is successful helper entry with a separated scratch buffer;
stack allocation, ABI, and the full stack handler remain separate.
