# Match both machines after JUMPDEST

## 1. Where this task sits

Phase 6 Handler equivalence. Compose the projected threaded dispatch and JUMPDEST handler with the two Rust steps.

## 2. What the developer needs to know

- `ThreadImage.lean` — where do the byte PCs differ by one before the handler executes?
- `ThreadImage.lean` — which semantics does the current bridge relate?
- `scripts/check-lean-proofs.sh` — which theorems does the gate audit?

## 3. The workflow

1. Identify the start and end states and restate the claim.
2. Prove the claim using the existing destination and handler lemmas.
3. Run `scripts/check-lean-proofs.sh` and commit.

## 4. The test cases

When the JUMPDEST handler returns to NEXT, its frame PC equals the Rust PC after the second step.
