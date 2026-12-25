# Implement extracted DUP1..16 and SWAP1..16 in the reference

## 1. Where this task sits

Phase 3 — extend the Rust reference to the stack-shuffling opcodes the firmware
table already dispatches (`0x80..0x8f`, `0x90..0x9f`).

## 2. What was done

- `crates/evm-ref` gains `dup` and `swap` helpers and match arms in `step`:
  - `DUPn` (`0x80 + n - 1`) duplicates the n-th stack word and advances `pc`,
    or reports `Underflow` when the stack is shorter than n.
  - `SWAPn` (`0x90 + n - 1`) exchanges the top word with the (n+1)-th word and
    advances `pc`, or reports `Underflow` when the stack has fewer than n+1 words.
- The arms mirror the firmware's `op_dup`/`op_swap` (`subs r0, #0x7f`/`#0x8f`,
  `cmp height, n` + `blo` underflow) and the pinned model's `0x80..0x8f` and
  `0x90..0x9f` branches.
- Test `dup_and_swap_stack_ops` covers DUP2 success and underflow, SWAP1 success
  and underflow, and SWAP2.
- Hax re-extraction emits `EvmRef.dup` and `EvmRef.swap` (loop-free `RustM`
  functions over `Vec` len/index/mut-index, `UScalar.sub`, `UScalar.cast`,
  `UScalar.add`).

## 3. Delivered

- Reference: `dup`, `swap`, and the two match arms in `step`.
- Extraction: regenerated `EvmRef/Extraction/Funs.lean` and `Types.lean`.

## 4. Open

The Lean proofs for these arms are not written yet. The remaining work is:
- a `U8` subtraction/cast lemma (`op - 127#u8` and `op - 143#u8` clamped),
- `dup_spec`/`swap_spec` for the extracted functions (both branches: short stack
  `Underflow` with PC unchanged, and success),
- `reference_dup_exact`/`reference_dup_underflow` and the SWAP analogues in
  `StopRefinement`,
- the model bridges in `Guillotine` (`dup_agreement`, `swap_agreement`, both
  underflows, out-of-gas, and `CheckedBlock.prepend_dup`/`prepend_swap`).

The gate currently passes (EvmRef 1875 jobs), since only extracted code and
tests changed.
