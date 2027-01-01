# Relate the ripple to byte memory

## Where this task sits

Phase 6 Thumb handler equivalence. Model the actual cursor and byte stores, then prove the 64-byte buffer projection and preservation outside it.

## Read first

- `ThumbMul.lean` — what does one row compute?
- `ThumbAdd.lean` — how does the little-endian byte view decode?
- `crates/evm-fw/asm/arith.S` — what does the loop write and when?

## Workflow

1. State the expected contract at the buffer seam.
2. Prove it using the source-anchored limb rules.
3. Run `scripts/check-lean-proofs.sh` and commit.

The model does not establish stack allocation, the helper ABI, or equivalence to the extracted Rust MUL.
