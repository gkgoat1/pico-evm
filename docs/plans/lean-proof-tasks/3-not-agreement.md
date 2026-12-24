# Prove extracted NOT and its EVM model agreement

## 1. Where this task sits

Phase 3 — extend the single-frame bitwise-opcode bridge from XOR to unary NOT (`0x19`).

## 2. Implementation and proof approach

- The reference pops one operand, computes `xor_word(a, ONES)`, pushes the result, and advances by one byte.
- `MulReference.repeat_byte` generalizes the existing extracted byte-repeat theorem and gives `ONES` a concrete array witness.
- `ones_decode` proves that this array decodes to `BitVec.allOnes 256`; `xor_allOnes` identifies XOR with it as bitwise complement.
- `reference_not_exact` therefore reuses `XorReference.xor_word_word`, rather than introducing a second 32-byte loop proof.

## 3. Delivered

- Reference: `reference_not_exact` and `reference_not_underflow`.
- Model: `not_agreement`, `not_underflow_agreement`, and `not_out_of_gas`.
- Composition: `CheckedBlock.prepend_not`.
- Supporting theorems: `repeat_byte`, `ones_value`, `ones_decode`, and `xor_allOnes`.
- All new public theorems are included in the axiom gate.

## 4. Scope

- The model rejects NOT below three gas; the reference has no gas meter and still computes it.
- The unary bridge preserves the lower stack and advances both PCs on success. Empty-stack underflow occurs before model gas charging.
- These are extracted-Rust/EVM-model results. The Thumb `evm_u256_not` loop and unary handler composition remain separate firmware obligations.
