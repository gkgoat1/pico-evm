# Match the extracted gate to honest local execution

## Where this task sits

Phase 8a Ideal MPC. With encoded ideal triples, prove that each extracted Beaver output byte matches the corresponding party’s local result.

## Read first

- `BeaverBytes.lean` — how are extracted share bytes read?
- `IdealDealer.lean` — which coordinates define one observer’s view?
- `scripts/check-lean-proofs.sh` — which claims enter the axiom audit?

## Workflow

1. State the correspondence for both parties and all byte positions.
2. Prove it using the existing extracted and ideal gate lemmas.
3. Add the theorem to the audit, run the gate, and commit.
