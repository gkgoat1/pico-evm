# Prove extracted AND/OR and their EVM model agreement

## 1. Where this task sits

Phase 3 — extend the single-frame word-opcode bridge to the bitwise opcodes
AND (`0x16`, arity 2) and OR (`0x17`, arity 2).

## 2. Implementation and proof approach

- The reference adds `and_word` and `or_word`, byte-wise loops over a forward
  range iterator, structurally identical to `xor_word`.
- `BitwiseReference` factors the loop induction once for both operators: the
  extracted loop agrees with `zipBytes (&&&)` / `zipBytes (|||)` over the
  big-endian byte lists; `fromBEBytes_and` / `fromBEBytes_or` lift that to
  256-bit `decode a &&& decode b` and `decode a ||| decode b`.
- The step wiring flips the operand lambda because the extracted opcodes call
  `and_word top second` after popping `second` then `top`.
- The two-pop underflow disjunction is extended with opcodes 22 and 23.

## 3. Delivered

- Reference: `reference_and_exact`, `reference_or_exact`,
  `reference_and_underflow`, `reference_or_underflow`.
- Model: `and_agreement`, `or_agreement`, `and_underflow_agreement`,
  `or_underflow_agreement`, `and_out_of_gas`, `or_out_of_gas`.
- Composition: `CheckedBlock.prepend_and`, `CheckedBlock.prepend_or`.
- Supporting: `BitwiseReference.and_word_word`, `or_word_word`.
- Tests: byte-level AND/OR results and both underflow shapes in `crates/evm-ref`.
- All new public theorems are included in `scripts/check-lean-proofs.sh`.

## 4. Scope

- The model rejects AND/OR below three gas; the reference has no gas meter and
  still executes them.
- These are extracted-Rust/EVM-model results. The firmware `evm_u256_and` and
  `evm_u256_or` loops and their handler composition remain separate Thumb
  obligations.
