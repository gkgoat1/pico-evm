# Relate bytewise AND to the RV32 word

## Where this task sits

Phase 8a Ideal MPC. Show that assembling the four low bytes commutes with XOR and AND, and transfers bytewise Beaver reconstruction to the extracted word opening.

## Read first

- `BeaverBytes.lean` — what does the per-byte reconstruction theorem establish?
- `Rv32Mask.lean` — what is unchanged after clearing the high bytes?
- `Rv32And.lean` — what separates the fast paths and the dealer path?

## Workflow

1. State the exact outcome at the extracted helper boundary.
2. Prove its reconstruction and cursor properties where applicable.
3. Run `scripts/check-lean-proofs.sh` and commit.
