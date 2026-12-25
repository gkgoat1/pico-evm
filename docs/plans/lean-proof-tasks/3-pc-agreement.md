# Prove extracted PC and its EVM model agreement

## 1. Where this task sits

Phase 3 — add PC (`0x58`) to the single-frame opcode bridge, with the 32-bit
program-counter representation made explicit.

## 2. Divergence and scope

The firmware's `op_pc` calls `evm_push_u32`, which pushes the bytecode counter as
a 32-bit big-endian word. The pinned EVM model pushes the model PC as a full
256-bit word. The reference now pushes the low 32 bits of `m.pc` via `word_u32`,
matching the firmware; the model bridge therefore requires the PC to fit in
32 bits (`hfit : m.pc.val < 2^32`), which is where the two agree.

## 3. Implementation and proof approach

- `crates/evm-ref` gains `word_u32` (big-endian four-byte word, the layout the
  firmware's `evm_push_u32` writes) and a `0x58` arm that pushes it and advances
  `pc`; Hax re-extracts both.
- `StopRefinement.reference_pc_exact` relates the arm to the pre-state with the
  word appended, decoding to `BitVec.ofNat 256 (m.pc.val % 2^32)`.
- `Guillotine.pc_agreement` shows both interpreters push the counter and advance
  one byte, the model charging `Gas.base`; `CheckedBlock.prepend_pc` composes PC
  into checked traces.

## 4. Delivered

- Reference: `reference_pc_exact`, `word_u32_val` (`decode` equals
  `BitVec.ofNat 256 v.val`), `bytes_u32`/`u32_bytes_eq` arithmetic helpers.
- Model: `pc_agreement`.
- Composition: `CheckedBlock.prepend_pc`.
- Tests: `pc_pushes_program_counter`; all new public theorems are in the gate.

## 5. Scope

- The 32-bit truncation is a representation limit of the firmware; programs whose
  PC exceeds 2^32 are outside the model agreement. The firmware `op_pc` handler
  and its helper ABI remain separate Thumb obligations.
