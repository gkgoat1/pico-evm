# Prove extracted PUSH0 and its EVM model agreement

## 1. Where this task sits

Phase 3 — complete PUSH0 (`0x5f`, EIP-3855) in the single-frame bridge.

## 2. Divergence found

The firmware's `evm_op_table` maps opcode `0x5f` to `op_push`, whose width is
`op - 0x5f = 0`: it zero-fills the scratch word, copies zero bytes, and pushes
zero. The pinned EVM model implements PUSH0 from `SHANGHAI`, charging `Gas.base`.
The Rust reference had no `0x5f` arm and fell through to `Invalid`, so both the
firmware and the model disagreed with it. This is a reference bug, now fixed.

## 3. Implementation and proof approach

- `crates/evm-ref` gains a `0x5f` arm that pushes `word_u8(0)` and advances `pc`;
  Hax re-extracts it as its own match arm.
- `StopRefinement.reference_push0` relates the arm to the pre-state with zero
  appended.
- `Guillotine.push0_agreement` shows both interpreters push zero and advance one
  byte, with the model charging `Gas.base` and requiring SHANGHAI.
- `push0_before_shanghai` records the fork divergence (pre-SHANGHAI the model
  rejects with `invalidOpcode`), and `push0_overflow_agreement` records the
  model's stack limit versus the reference's lack of cap.
- `CheckedBlock.prepend_push0` composes PUSH0 into checked traces.

## 4. Delivered

- Reference: `reference_push0`.
- Model: `push0_agreement`, `push0_before_shanghai`, `push0_overflow_agreement`.
- Composition: `CheckedBlock.prepend_push0`.
- Test `push0_pushes_zero`; all new public theorems are in the gate.

## 5. Scope

- These are extracted-Rust/EVM-model results; the firmware `op_push` path for
  width 0 and its handler composition remain separate Thumb obligations.
