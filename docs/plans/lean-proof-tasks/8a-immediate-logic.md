# Prove reconstruction for public immediate logic

## 1. Where this task sits

Phase 8a — per-opcode lifting. Use the checked share encoder to verify the extracted XOR, AND and OR immediate helpers.

## 2. What the developer needs to know

- `crates/mpc-ref/src/rv32.rs` — `xor_imm`, `and_imm` and `or_imm` are local when the immediate is public.
- `MpcRef/Verification/ShareEncoding.lean` — opens an encoded pair of RV32 shares.
- `scripts/check-lean-proofs.sh` — builds the extraction and audits the new theorems.

This slice excludes instruction decoding, state updates and guest-view privacy.

## 3. The workflow

1. Apply the extracted low-word decoder and share encoder to each helper.
2. Prove the 32-bit reconstruction equations.
3. Run the proof gate and commit.

## 4. The test cases

| Input | Expected opened result |
| --- | --- |
| XOR with a public immediate | The clear input XOR the immediate. |
| AND with a public immediate | The clear input AND the immediate. |
| OR with a public immediate | The clear input OR the immediate. |
