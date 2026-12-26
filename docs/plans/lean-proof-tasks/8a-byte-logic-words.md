# Verify the extracted full-word XOR and AND

## Where this task sits

Phase 8a Ideal MPC. Discharge the initial array allocation and derive the operation at all 32 byte positions.

## Read first

- `MpcRef/Extraction/Funs.lean` — which operations does the extracted loop or gate call?
- `ByteRange.lean` — how does the forward cursor progress?
- `Algebra.lean` — what does a valid bitwise triple guarantee?

## Workflow

1. State the exact result at the extracted boundary.
2. Prove the result without adding axioms.
3. Run `scripts/check-lean-proofs.sh` and commit.

## Case

The full-width loops work for arbitrary 32-byte operands.
