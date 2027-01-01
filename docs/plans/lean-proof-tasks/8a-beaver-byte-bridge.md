# Relate extracted Beaver AND to the ideal algebra

## Where this task sits

Phase 8a Ideal MPC. Compose the extracted byte operations and prove reconstruction under the pointwise valid-triple relation.

## Read first

- `MpcRef/Extraction/Funs.lean` — which operations does the extracted loop or gate call?
- `ByteRange.lean` — how does the forward cursor progress?
- `Algebra.lean` — what does a valid bitwise triple guarantee?

## Workflow

1. State the exact result at the extracted boundary.
2. Prove the result without adding axioms.
3. Run `scripts/check-lean-proofs.sh` and commit.

## Case

The opened output byte equals the AND of the opened input bytes.
