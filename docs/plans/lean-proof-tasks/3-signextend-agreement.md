# Prove extracted SIGNEXTEND and its EVM model agreement

## 1. Where this task sits

Phase 3 — extend the single-frame word-opcode bridge to SIGNEXTEND (`0x0b`, arity 2).

## 2. Implementation and proof approach

- The reference adds `signextend_word`: an OR scan over the first 31 index bytes
  detects an oversized index; otherwise the low index byte selects the sign byte
  and the leading bytes of the value word are filled with the sign replicate.
- `SignExtendReference` proves both extracted loops (`loop0_agrees`, `loop1_agrees`)
  and the byte-level specification `signextSpec` of `signextend_word`.
- `SignExtendModel` introduces the big-endian value `beVal`, proves the byte
  extraction and append lemmas, and relates `signextSpec` to
  `EvmSpec.Word.signextend` (`decode_signextSpec`) via the two's-complement
  test-bit/sign-bit correspondence.
- The reference step uses `binary_success` with the operand order the extracted
  arm uses (it pops the index then the value); the two-pop underflow helper gains
  opcode 11.

## 3. Delivered

- Reference: `reference_signextend_exact`, `reference_signextend_underflow`.
- Model: `signextend_agreement`, `signextend_underflow_agreement`,
  `signextend_out_of_gas`.
- Composition: `CheckedBlock.prepend_signextend`.
- Supporting: `SignExtendReference.signextend_word_agrees`,
  `SignExtendModel.decode_signextSpec`.
- Tests: sign extension of a negative low byte, positive low byte, byte index 30,
  index 31, oversized index, and underflow in `crates/evm-ref`.
- All new public theorems are included in `scripts/check-lean-proofs.sh`.

## 4. Scope

- The model rejects SIGNEXTEND below five gas (0x0b uses `Gas.low`); the reference
  has no gas meter and still executes it.
- These are extracted-Rust/EVM-model results. The firmware `evm_u256_signextend`
  helper and its handler composition remain separate Thumb obligations.
