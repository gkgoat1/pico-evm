# Prove extracted BYTE and its EVM model agreement

## 1. Where this task sits

Phase 3 — extend the single-frame word-opcode bridge to BYTE (`0x1a`).

## 2. Implementation and proof approach

- The reference pops an index word and a source word, decodes the index with the proved 32-bit `dest_index`, selects byte `31 - i` of the big-endian word, and zero-fills the result (`word_u8`).
- Indices ≥ 32 or with nonzero high bytes (decoder rejection) yield zero on both sides, so the agreement is unconditional.
- `StopRefinement.decode_byte_value` proves the model's shift-and-mask form (`x >>> (8*(31-i)) % 256`) equals the reference's direct array read; the bridge composes it with `decode_word_u8` for the zero branches.

## 3. Delivered

- Reference: `reference_byte_exact` and `reference_byte_underflow`.
- Model: `byte_agreement`, `byte_underflow_agreement`, and `byte_out_of_gas`.
- Composition: `CheckedBlock.prepend_byte`.
- Supporting: `decode_byte_value`, `StopRefinement.value_byte`, and the gated `indexRead`-style plain-read reductions.
- Tests: endpoints 0/1/30/31, an in-range 32-rejection case, an oversized index, and empty-stack underflow.
- All new public theorems are included in `scripts/check-lean-proofs.sh`.

## 4. Scope

- The model rejects BYTE below three gas; the reference has no gas meter and still executes it.
- These are extracted-Rust/EVM-model results. The firmware's `evm_u256_byte` loop and its handler composition remain separate Thumb obligations.
