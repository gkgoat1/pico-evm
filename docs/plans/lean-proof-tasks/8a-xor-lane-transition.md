# Keep the XOR simulator state composable

## Where this task sits

Phase 8a Ideal MPC. Return a typed register file from the single-instruction simulator, and prove its byte projection is unchanged.

## Read first

- `Rv32Xor.lean` — what does the extracted step prove about x0, the PC, and triples?
- `ShareEncoding.lean` — how is a 32-bit lane encoded in a register?
- `scripts/check-lean-proofs.sh` — which theorems does the axiom gate cover?

## Workflow

1. State the transition or composition theorem at the named cutpoint.
2. Check the Lean proof and add its result to the axiom gate.
3. Run `scripts/check-lean-proofs.sh` and commit.

## Test case

A write to x0 leaves canonical zero.
