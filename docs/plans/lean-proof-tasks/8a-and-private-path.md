# Connect the two-secret register AND path to its triple

## Where this task sits

Phase 8a Ideal MPC. Use the pool theorem to identify the consumed triple and compose the ordered mask and Beaver calls. State their outcomes as premises, not a reconstruction theorem.

## Read first

- `crates/mpc-ref/src/rv32.rs` — how do the cursor and AND fast paths interact?
- `MpcRef/Extraction/Funs.lean` — what does each extracted success or error return?
- `scripts/check-lean-proofs.sh` — where does the axiom audit register the theorem?

## Workflow

1. State the invariant and exact extracted outcome.
2. Prove the result and audit its axioms.
3. Run `scripts/check-lean-proofs.sh` and commit.

## Case

When both public tests are false, success consumes one triple; exhaustion does not reach the gate.
