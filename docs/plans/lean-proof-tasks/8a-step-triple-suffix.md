# Commit a register write with triple consumption

## Where this task sits

Phase 8a Ideal MPC. Generalize successful writeback to return the exact suffix at the decoded pool cursor.

## Read first

- `Rv32And.lean` — what does the helper prove about reconstruction and its cursor?
- `Rv32Xor.lean` — how does successful writeback normalize x0?
- `MpcRef/Extraction/Funs.lean` — where does the extracted step drop used triples?

## Workflow

1. State the exact extracted outcome at the named boundary.
2. Prove the outcome without adding axioms or making a privacy claim.
3. Run `scripts/check-lean-proofs.sh` and commit.

## Case

Cursor zero preserves the entire slice; cursor one drops its first element.
