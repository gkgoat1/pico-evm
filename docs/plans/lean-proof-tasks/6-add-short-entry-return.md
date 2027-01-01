# Verify ADD underflow through the saved caller frame

## Where this task sits

Phase 6 Thumb handler equivalence. Prove that the singleton scratch copy and height store preserve the return reads under separation, then compose with Rust underflow.

## Read first

- `ThumbAddMemory.lean` — what does the body write before transfer?
- `ThumbAddExit.lean` — which words must remain readable for return?
- `StopRefinement.lean` — which status and PC does Rust return?

## Workflow

1. State the entry premises at the projected handler seam.
2. Compose the prior body and transfer theorems.
3. Run `scripts/check-lean-proofs.sh` and commit.

The arithmetic helper ABI, assembled decoding, and permissions are outside this projection.
