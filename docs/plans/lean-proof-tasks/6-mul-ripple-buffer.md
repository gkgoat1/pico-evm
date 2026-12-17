# Verify addition into the MUL product buffer

## Where this task sits

Phase 6 Thumb handler equivalence. Prove the ripple loop preserves length and adds a weighted value modulo the buffer width, including early zero and end-of-buffer exits.

## Read first

- `crates/evm-fw/asm/arith.S` — how do `evm_ripple` and `evm_u256_mul_full` update the product?
- `ThumbAdd.lean` — how are little-endian bytes interpreted?
- `6-mul-scope.md` — which MUL obligations remain separate?

This batch models arithmetic at resolved byte accesses, not permission checks or the ABI.

## Workflow

1. State the arithmetic contract, with the carry and buffer bounds.
2. Prove it against the source-anchored projection.
3. Run `scripts/check-lean-proofs.sh` and commit.

## Check

Adding 1 at byte 0 of [255, 255] produces [0, 0].
