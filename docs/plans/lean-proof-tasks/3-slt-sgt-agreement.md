# Prove extracted SLT/SGT and their EVM model agreement

## 1. Where this task sits

Phase 3 — extend the single-frame word-opcode bridge to the signed comparison
opcodes SLT (`0x12`, arity 2) and SGT (`0x13`, arity 2).

## 2. Implementation and proof approach

- The reference adds `words_slt`, which reads the top bit of byte 0 of each
  word (`>> 7`), returns `a`'s sign when the sign bits differ, and otherwise
  falls through to `words_lt`. SGT reuses it with the operands swapped.
- `msb_decode` proves the decoded word's `BitVec.msb` is the high bit of byte 0,
  via `decode_div_top` (`toNat / 2^255 = byte0 / 128`) and
  `decode_byte_value`.
- `toInt_lt_iff` characterizes signed order: differ in sign bit, or equal sign
  bits and unsigned-less. The extracted operation's branch matches this case
  split exactly (differing signs → `sa != 0`; equal signs → `words_lt`).
- The two-pop underflow helper is extended with opcodes 18 and 19.

## 3. Delivered

- Reference: `reference_slt_exact`, `reference_sgt_exact`,
  `reference_slt_underflow`, `reference_sgt_underflow`.
- Model: `slt_agreement`, `sgt_agreement`, `slt_underflow_agreement`,
  `sgt_underflow_agreement`, `slt_out_of_gas`, `sgt_out_of_gas`.
- Composition: `CheckedBlock.prepend_slt`, `CheckedBlock.prepend_sgt`.
- Supporting: `words_slt_agrees`, `toInt_lt_iff`, `msb_decode`,
  `decode_div_top`, `u8_shr7`, `u8_bne_zero`.
- Tests: signed comparison cases (negative vs positive, both directions, equal
  words, same-sign order) and both underflow shapes in `crates/evm-ref`.
- All new public theorems are included in `scripts/check-lean-proofs.sh`.

## 4. Scope

- The model rejects SLT/SGT below three gas; the reference has no gas meter and
  still executes them.
- These are extracted-Rust/EVM-model results. The firmware `evm_u256_slt` and
  `evm_u256_sgt` helpers remain separate Thumb obligations.
