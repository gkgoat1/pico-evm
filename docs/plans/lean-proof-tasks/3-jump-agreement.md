# Prove the extracted JUMP step and its EVM model agreement

## 1. Where this task sits

Phase 3 — extend the single-frame reference/model bridge from JUMPI to unconditional JUMP.

## 2. What the developer needs to know

- `crates/evm-ref/src/lib.rs` implements opcode `0x56`: it pops one destination, decodes a 32-bit target, accepts only an instruction-start JUMPDEST, and otherwise returns `Invalid`.
- `EvmSpec.step` charges `Gas.mid` after the pop, checks its initialized jump table, and transfers control on success.
- `JumpScan.lookup_agrees` already relates the reference's PUSH-aware scan to the model table; `target_decode_value` relates accepted destinations to the 256-bit word and rejects oversized words.
- Each model branch must use the stack witness and step equation from the same concrete reference outcome theorem. Combining a generic theorem's witness with another theorem's step equation is ill-typed.

## 3. Delivered

- Reference: `reference_jump`, `reference_jump_valid`, `reference_jump_invalid_target`, `reference_jump_oversized`, and `reference_jump_underflow`.
- Model: `jump_agreement`, `jump_underflow_agreement`, and the explicit gas-boundary theorem `jump_out_of_gas`.
- Composition: `CheckedBlock.prepend_jump`, covering forward and backward jumps to validated destinations.
- Tests: successful JUMP, invalid and oversized destinations, and empty-stack underflow.
- All new public theorems are included in `scripts/check-lean-proofs.sh`.

## 4. Scope and boundaries

- Gas remains outside `FrameMatch`. The model rejects JUMP below eight gas; the reference has no gas meter and still executes it.
- The agreement theorem concerns accepted destinations and invalid-jump outcomes, with the model's initialized jump table and a 32-bit code-size bound.
- This is extracted-Rust/EVM-model equivalence. It does not assert instruction-level firmware equivalence, decoder correctness, or the firmware jump-map routing theorem.
- The firmware's separate `evm_take_jump` proof remains necessary; do not infer it from this model bridge.
