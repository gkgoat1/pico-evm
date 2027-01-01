# Compose clear correctness for XOR sequences

## Where this task sits

Phase 8a Ideal MPC. Apply the clear-step equation along a public list of XOR words.

## Read first

- `Rv32Xor.lean`: read `runSupplied` for the composition boundary.
- `RegisterLogic.lean`: read `clear_u32_correct` for the reconstruction equation.
- `scripts/check-lean-proofs.sh`: register the new theorem in the axiom gate.

## Workflow

1. State the clear model at the relevant instruction boundary.
2. Prove exact register correspondence, not only writeback to the destination.
3. Run `scripts/check-lean-proofs.sh` and commit.

## Cases

When a later XOR reads an earlier result, it uses the updated value.
