# Match an extracted XOR step to clear registers

## Where this task sits

Phase 8a Ideal MPC. Show that reconstructing every register after the extracted step gives the clear XOR transition.

## Read first

- `Rv32Xor.lean`: read `step_xor` for the x0 resets and writeback.
- `RegisterLogic.lean`: read `clear_u32_correct` for the reconstruction equation.
- `scripts/check-lean-proofs.sh`: register the new theorem in the axiom gate.

## Workflow

1. State the clear model at the relevant instruction boundary.
2. Prove exact register correspondence, not only writeback to the destination.
3. Run `scripts/check-lean-proofs.sh` and commit.

## Cases

A destination of x0 discards the write. A source of x0 reads zero.
