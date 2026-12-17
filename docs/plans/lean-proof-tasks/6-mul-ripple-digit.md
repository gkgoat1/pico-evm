# Verify the MUL ripple digit

## Where this task sits

Phase 6 Thumb handler equivalence. Show that MULS on two bytes preserves the exact product and that the ripple ADD, mask and shift split the exact byte sum.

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

255 × 255 is 65,025; adding 255 gives low byte 0 and carry 255.
