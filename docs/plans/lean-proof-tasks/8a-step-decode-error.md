# Preserve guest state on a decode error

## Where this task sits

Phase 8a Ideal MPC. The extracted step returns a decode error with only the initial x0 normalization applied. PC, RAM, seed state, and the input triple slice stay unchanged.

## Read first

- `Rv32And.lean` — how does the helper report an empty pool?
- `MpcRef/Extraction/Funs.lean` — which state does the decode-error branch return?
- `scripts/check-lean-proofs.sh` — where does the new theorem enter the axiom audit?

## Workflow

1. Identify the exact extracted error and its state.
2. Prove the equation without new axioms.
3. Add the theorem to the audit, run the gate, and commit.

## Case

Exhaustion before writeback does not advance the PC or consume an entry.
