# Verify the extracted low-word mask

## Where this task sits

Phase 8a Ideal MPC. Use the cursor theorem to prove that `mask_low32` clears the high 28 bytes in both lanes and leaves the four low bytes unchanged. Read `MpcRef/Extraction/Funs.lean` at `mask_low32_loop.body`.

## Workflow

1. State the exact extracted result at the named boundary.
2. Prove it without new axioms.
3. Run `scripts/check-lean-proofs.sh` and commit.

## Case

Bytes 27 and 28 are on opposite sides of the mask boundary.
