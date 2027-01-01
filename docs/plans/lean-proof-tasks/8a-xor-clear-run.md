# Reconstruct and replay the same bounded XOR run

## Where this task sits

Phase 8a Ideal MPC. Combine clear-register correctness and local replay for the fetched Rust run.

## Read first

- `Rv32XorFetch.lean`: read `run_xor_eq` for the fetch conditions.
- `RegisterLogic.lean`: read `clear_u32_correct` for the reconstruction equation.
- `scripts/check-lean-proofs.sh`: register the new theorem in the axiom gate.

## Workflow

1. State the clear model at the relevant instruction boundary.
2. Prove exact register correspondence, not only writeback to the destination.
3. Run `scripts/check-lean-proofs.sh` and commit.

## Cases

A valid program from PC zero yields the clear result and both local views, with no triples consumed.
