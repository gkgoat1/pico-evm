# Run the Rust reference through the taken destination

## 1. Where this task sits

Phase 6 Handler equivalence. Use the validated byte to execute the extracted JUMPDEST step after a successful taken JUMPI.

## 2. What the developer needs to know

- `StopRefinement.lean` — what does `reference_jumpdest` need to advance the PC?
- `ThreadImage.lean` — which semantics does the current bridge relate?
- `scripts/check-lean-proofs.sh` — which theorems does the gate audit?

## 3. The workflow

1. Identify the start and end states and restate the claim.
2. Prove the claim using the existing destination and handler lemmas.
3. Run `scripts/check-lean-proofs.sh` and commit.

## 4. The test cases

The two steps end at destination plus one, with the JUMPI operands removed.
