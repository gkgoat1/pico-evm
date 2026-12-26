# Verify the extracted triple-pool guard

## Where this task sits

Phase 8a Ideal MPC. Show that, for an in-bounds cursor, the guard tests how many triples remain.

## Read first

- `crates/mpc-ref/src/rv32.rs` — how do the cursor and AND fast paths interact?
- `MpcRef/Extraction/Funs.lean` — what does each extracted success or error return?
- `scripts/check-lean-proofs.sh` — where does the axiom audit register the theorem?

## Workflow

1. State the invariant and exact extracted outcome.
2. Prove the result and audit its axioms.
3. Run `scripts/check-lean-proofs.sh` and commit.

## Case

At the end of the pool a positive request returns ShortTriples.
