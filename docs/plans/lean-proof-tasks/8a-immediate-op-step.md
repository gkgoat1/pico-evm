# Lift immediate logic into RV32 writeback

## Where this task sits

Phase 8a Ideal MPC. Compose the operation with the common full-step writeback and x0 normalization.

## Read first

- `crates/mpc-ref/src/rv32.rs` — which immediate operations consume no triples?
- `ShareEncoding.lean` — what does the extracted encoding guarantee?
- `Rv32Xor.lean` — how do successful writebacks normalize x0?

## Workflow

1. State the claim at the extracted function boundary.
2. Prove it with explicit instruction fields and no added axioms.
3. Run `scripts/check-lean-proofs.sh` and commit.

## Cases

All three instructions leave the triple slice unchanged.
