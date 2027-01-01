# Decode RV32 immediate logic

## Where this task sits

Phase 8a Ideal MPC. Prove the extracted immediate decoder yields an arithmetic right shift by 20, and selects XORI, ORI, or ANDI from the opcode and funct3.

## Read first

- `crates/mpc-ref/src/rv32.rs` — which immediate operations consume no triples?
- `ShareEncoding.lean` — what does the extracted encoding guarantee?
- `Rv32Xor.lean` — how do successful writebacks normalize x0?

## Workflow

1. State the claim at the extracted function boundary.
2. Prove it with explicit instruction fields and no added axioms.
3. Run `scripts/check-lean-proofs.sh` and commit.

## Cases

Negative immediates retain the sign bit.
