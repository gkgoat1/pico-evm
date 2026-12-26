# Decode RV32 register AND

## Where this task sits

Phase 8a Ideal MPC. Connect the R-type AND encoding and decoded register fields to the extracted helper.

## Read first

- `Rv32And.lean` — what does the helper prove about reconstruction and its cursor?
- `Rv32Xor.lean` — how does successful writeback normalize x0?
- `MpcRef/Extraction/Funs.lean` — where does the extracted step drop used triples?

## Workflow

1. State the exact extracted outcome at the named boundary.
2. Prove the outcome without adding axioms or making a privacy claim.
3. Run `scripts/check-lean-proofs.sh` and commit.

## Case

A successful helper result becomes a register write at PC + 4 and preserves the returned pool.
