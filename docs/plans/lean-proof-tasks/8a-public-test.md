# Verify extracted public-share classification

## Where this task sits

Phase 8a Ideal MPC. Prove that the extracted 32-byte equality check returns true exactly when the server lane is all zero.

## Read first

- `Rv32MixedLogic.lean` — how does execution use step budgets?
- `Rv32And.lean` — what decides the number of consumed triples?
- `ByteLogic.lean` — how does extraction construct the zero byte array?

## Workflow

1. State the contract against the extracted program.
2. Prove the contract and add it to the axiom audit.
3. Run `scripts/check-lean-proofs.sh` and commit.

This batch proves correctness, not whether the classification can be hidden.
