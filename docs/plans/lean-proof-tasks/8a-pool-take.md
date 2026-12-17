# Verify exact triple-pool consumption

## Where this task sits

Phase 8a Ideal MPC. Prove that a successful take returns the indexed triple and advances one slot; exhaustion preserves the pool.

## Read first

- `crates/mpc-ref/src/rv32.rs` — how do the cursor and AND fast paths interact?
- `MpcRef/Extraction/Funs.lean` — what does each extracted success or error return?
- `scripts/check-lean-proofs.sh` — where does the axiom audit register the theorem?

## Workflow

1. State the invariant and exact extracted outcome.
2. Prove the result and audit its axioms.
3. Run `scripts/check-lean-proofs.sh` and commit.

## Case

At the last slot, one take succeeds and the next fails.
