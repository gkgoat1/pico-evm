# Verify the extracted MUL accumulator digit

## Where this task sits

Phase 6 Thumb handler equivalence. Checked Rust multiplication, addition, cast and shift yield one byte and a carry bounded by 255. The maximum sum is 65,535.

## Read first

- `EvmRef/Extraction/Funs.lean` — which checked operations must succeed?
- `AddReference.lean` — how does the reverse iterator advance?
- `ThumbMul.lean` — what value must the register-sized intermediates represent?

## Workflow

1. State a contract for the extracted operation.
2. Prove it using the scalar bounds and accumulator width.
3. Run `scripts/check-lean-proofs.sh` and commit.

This batch does not yet establish the outer loop, carry propagation beyond the row, or the final slice copy.
