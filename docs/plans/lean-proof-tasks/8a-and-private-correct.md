# Reconstruct the private RV32 register AND helper

## Where this task sits

Phase 8a Ideal MPC. Combine the mask, Beaver, and triple-pool theorems for successful private AND. Keep the public-operand tests explicit.

## Read first

- `BeaverBytes.lean` — what does the per-byte reconstruction theorem establish?
- `Rv32Mask.lean` — what is unchanged after clearing the high bytes?
- `Rv32And.lean` — what separates the fast paths and the dealer path?

## Workflow

1. State the exact outcome at the extracted helper boundary.
2. Prove its reconstruction and cursor properties where applicable.
3. Run `scripts/check-lean-proofs.sh` and commit.
