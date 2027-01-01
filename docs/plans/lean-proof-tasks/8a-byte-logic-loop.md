# Verify the extracted XOR and AND byte loops

## Where this task sits

Phase 8a Ideal MPC. Prove a common forward-loop invariant and specialize it to the two byte operations.

## Read first

- `MpcRef/Extraction/Funs.lean` — which operations does the extracted loop or gate call?
- `ByteRange.lean` — how does the forward cursor progress?
- `Algebra.lean` — what does a valid bitwise triple guarantee?

## Workflow

1. State the exact result at the extracted boundary.
2. Prove the result without adding axioms.
3. Run `scripts/check-lean-proofs.sh` and commit.

## Case

The loop changes exactly the selected interval, using the two input bytes at each index.
