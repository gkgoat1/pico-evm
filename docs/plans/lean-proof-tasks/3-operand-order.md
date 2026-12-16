# Match SUB operand order

## 1. Where this task sits

Phase 3 — agreement with the EVM model. Correct the Rust baseline before proving its arithmetic handlers.

## 2. What the developer needs to know

- `crates/evm-ref/src/lib.rs` — stack order at `step`.
- `crates/evm-fw/asm/evm.S` — `evm_binop` passes the top word as the first operand.
- `EvmSpec/Gas.lean` in the pinned model — `SUB` computes first minus second.

**Run:** `cargo test -p evm-ref`; `cargo hax extract evm-ref`; `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Confirm the order at the three implementations.
2. Add the signed-wrap regression at the existing `step` seam.
3. Fix the order and regenerate the Lean reference.
4. Run the proof and test checks.

## 4. The test case

With 5 below 3, SUB leaves the 256-bit encoding of −2 on stack.
