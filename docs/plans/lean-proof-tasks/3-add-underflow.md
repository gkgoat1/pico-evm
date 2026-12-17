# Check ADD on a short stack

## 1. Where this task sits

Phase 3 — check ADD’s exceptional outcome against the independent EVM model.

## 2. What the developer needs to know

- `crates/evm-ref/src/lib.rs` — ADD attempts both operand pops before returning underflow.
- `EvmRef/Verification/StopRefinement.lean` — the extracted pop lemmas and successful ADD proof.
- `EvmRef/Verification/Guillotine.lean` — the model bridge, which must compare errors without assuming a returned model frame.

This proof does not cover Thumb stack checks or establish rollback of the extracted stack.

## 3. The workflow

1. Prove empty and singleton stack cases for the extracted step.
2. Show the model reports underflow before charging gas.
3. Audit the combined theorem with `scripts/check-lean-proofs.sh`.

## 4. The test cases

| Case | Expected |
| --- | --- |
| ADD with no operands | Both report underflow; the Rust stack stays empty. |
| ADD with one operand | Both report underflow; Rust has popped the sole operand. |
