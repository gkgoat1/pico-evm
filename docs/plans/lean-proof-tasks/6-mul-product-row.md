# Account for a full row of partial products

## Where this task sits

Phase 6 Thumb handler equivalence. Compose ripple calls for one operand byte and a little-endian row of the other operand.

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

A row for [255, 1] and multiplier 2 adds 1,022 at index zero.
