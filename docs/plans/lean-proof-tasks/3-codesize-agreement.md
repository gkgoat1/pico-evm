# Prove extracted CODESIZE (0x38) and its EVM model agreement

## 1. Where this task sits

Phase 3 — add CODESIZE (`0x38`) to the single-frame opcode bridge, the same
shape as the earlier PC (`0x58`) slice.

## 2. Divergence and scope

The firmware's `op_codesize` (`evm.S:1245`) loads the code length from the
frame (`[r4, #4]`) and calls `evm_push_u32`, pushing it as a 32-bit big-endian
word. The pinned model pushes `Word.ofNat s.code.size`, the full 256-bit length.
The reference was missing the opcode entirely; it now pushes `word_u32` of the
code length and advances one byte, matching the firmware. The model bridge
therefore requires the code length to fit in 32 bits
(`hfit : m.code.val.length < 2^32`).

## 3. Implementation and proof approach

- `crates/evm-ref/src/lib.rs` gains a `0x38` arm pushing `word_u32(m.code.len() as u32)`
  and advancing the PC, mirroring the firmware's `evm_push_u32`; Hax re-extracts it.
- `StopRefinement.reference_codesize_exact` relates the arm to the pre-state:
  the `Vec.len` result is read once, cast to `U32`, and the pushed word decodes
  to `BitVec.ofNat 256 (m.code.val.length % 2^32)`.
- `Guillotine.codesize_agreement` shows both interpreters push the length and
  advance one byte, the model charging `Gas.base`; `CheckedBlock.prepend_codesize`
  composes CODESIZE into checked traces.

## 4. Delivered

- Reference: `reference_codesize_exact` (existential over the `Vec.len`
  result `u`, the word `w`, the next PC `p` and the appended stack).
- Model: `codesize_agreement`.
- Composition: `CheckedBlock.prepend_codesize`.
- Tests: `push0_pushes_zero`'s neighbor `codesize_pushes_code_length` (26 total).
- Gate: all three theorems are in `scripts/check-lean-proofs.sh`.

## 5. Scope

- The 32-bit truncation is the same firmware representation limit as PC; codes
  longer than 2^32 bytes are outside the model agreement.
- The firmware `op_codesize` Thumb handler and its helper ABI remain separate
  obligations.
