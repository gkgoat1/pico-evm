# Prove extracted EQ/ISZERO and their EVM model agreement

## 1. Where this task sits

Phase 3 — extend the single-frame word-opcode bridge to the comparison opcodes
EQ (`0x14`, arity 2) and ISZERO (`0x15`, arity 1).

## 2. Implementation and proof approach

- The reference scans the 32 big-endian bytes: `words_equal` returns false on the
  first differing byte, `word_iszero` returns false on the first nonzero byte,
  and each step pushes `word_u8 1` or `word_u8 0` (conditional push).
- The extracted loops are forward range iterators, proved by induction on
  `32 - n.val`. The spec is stated over the little-endian `ThumbAdd.value` of
  the remaining suffix, which avoids per-byte `BitVec`/`U8` bridging.
- `decode_inj` (big-endian byte list injectivity from equal 256-bit decodings),
  `decode_zero_iff` (decoding is zero iff all bytes are zero), and
  `decode_word_u8_val` connect the loop results to the model's `Word.eq` and
  `Word.iszero`.
- Because the result push sits inside each Boolean branch, the reference step
  proofs use dedicated branch-body definitions (`unaryCondBody`, `condPushBody`)
  rather than the unconditional `unaryBody`/`binaryBody`.

## 3. Delivered

- Reference: `reference_eq_exact`, `reference_iszero_exact`,
  `reference_eq_underflow`, `reference_iszero_underflow`.
- Model: `eq_agreement`, `iszero_agreement`, `eq_underflow_agreement`,
  `iszero_underflow_agreement`, `eq_out_of_gas`, `iszero_out_of_gas`.
- Composition: `CheckedBlock.prepend_eq`, `CheckedBlock.prepend_iszero`.
- Supporting: `value_zero_iff`, `value_inj`, `decode_inj`, `decode_zero_iff`,
  `word_iszero_agrees`, `words_equal_agrees`, `decode_word_u8_val`.
- Tests: equal words, differing words, zero and nonzero ISZERO, and both
  underflow shapes in `crates/evm-ref`.
- All new public theorems are included in `scripts/check-lean-proofs.sh`.

## 4. Scope

- The model rejects EQ/ISZERO below three gas; the reference has no gas meter and
  still executes them.
- These are extracted-Rust/EVM-model results. The firmware `evm_u256_eqw` and
  `evm_u256_iszerow` loops and their handler composition remain separate Thumb
  obligations.
