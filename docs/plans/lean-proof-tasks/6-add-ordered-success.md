# Match the ordered ADD result to Rust

## Where this task sits

Phase 6 Thumb handler equivalence. Use the ordered-body equality and disjoint height store to transfer the resolved success theorem to the byte-backed frame.

## Read first

- `ThumbAddMemory.lean` — what does the body write before transfer?
- `ThumbAddExit.lean` — which words must remain readable for return?
- `StopRefinement.lean` — which status and PC does Rust return?

## Workflow

1. State the entry premises at the projected handler seam.
2. Compose the prior body and transfer theorems.
3. Run `scripts/check-lean-proofs.sh` and commit.

The arithmetic helper ABI, assembled decoding, and permissions are outside this projection.
