# Prove well-formed PUSH1 agreement

## 1. Where this task sits

Phase 3 — EVM model agreement. Add a stack-writing instruction to the checked subset.

## 2. What the developer needs to know

- `crates/evm-ref/src/lib.rs` — `step` and `word_u8`.
- `EvmRef/Verification/Guillotine.lean` — the frame relation and gas boundary.
- `EvmSpec/Machine.lean` in the pinned model — PUSH charges gas and pads missing bytes.

**Run:** `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Compare the operand and stack layouts.
2. Prove zero extension of the extracted 32-byte word.
3. Relate the two PUSH1 steps with an available immediate and stack space.
4. Audit the proof and record the truncated-byte boundary.

## 4. The test case

A complete `PUSH1 b` advances two bytes and pushes the unsigned value of `b`. The external model charges gas.
