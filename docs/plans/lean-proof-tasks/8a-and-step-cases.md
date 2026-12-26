# Compose clear AND instruction cases

## 1. Where this task sits

Phase 8a Ideal MPC. Combine public and private successful paths in one theorem that accounts for triple consumption.

## 2. What the developer needs to know

- `Rv32And.lean` — which helper outcomes determine instruction writeback?
- `Rv32XorClear.lean` — how does reconstruction model the x0 reset?
- `scripts/check-lean-proofs.sh` — where do the new theorems enter the axiom audit?
- Keep the flag and dealer premises explicit. This task does not prove privacy.

## 3. The workflow

1. Identify the extracted step and the clear-register postcondition.
2. Prove the claim, including the unused triple slice.
3. Run `scripts/check-lean-proofs.sh` and commit.

## 4. The test cases

The public paths retain the slice; the private path uses exactly its first valid triple.
