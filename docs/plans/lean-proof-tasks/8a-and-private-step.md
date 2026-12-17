# Prove clear correctness for a private RV32 AND instruction

## Where this task sits

Phase 8a Ideal MPC. Compose decode, the private AND helper, and the shared writeback rule.

## Read first

- `Rv32And.lean` — what does the helper prove about reconstruction and its cursor?
- `Rv32Xor.lean` — how does successful writeback normalize x0?
- `MpcRef/Extraction/Funs.lean` — where does the extracted step drop used triples?

## Workflow

1. State the exact extracted outcome at the named boundary.
2. Prove the outcome without adding axioms or making a privacy claim.
3. Run `scripts/check-lean-proofs.sh` and commit.

## Case

Given valid first triple and false public tests on normalized operands, the instruction reconstructs AND and consumes one entry, even for rd = x0.
