# Simulate a supplied XOR sequence for either party

## Where this task sits

Phase 8a Ideal MPC. Replay each local transition and prove equality to the corresponding extracted register view after the entire sequence.

## Read first

- `Rv32Xor.lean` — what does the extracted step prove about x0, the PC, and triples?
- `ShareEncoding.lean` — how is a 32-bit lane encoded in a register?
- `scripts/check-lean-proofs.sh` — which theorems does the axiom gate cover?

## Workflow

1. State the transition or composition theorem at the named cutpoint.
2. Check the Lean proof and add its result to the axiom gate.
3. Run `scripts/check-lean-proofs.sh` and commit.

## Test case

When the observer input is fixed, changing the other lane does not change the final view.
