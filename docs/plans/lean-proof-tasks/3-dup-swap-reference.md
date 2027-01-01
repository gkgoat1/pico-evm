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

## 4. Delivered (extraction layer)

- `u8_sub_val`: `U8` subtraction of a fitting subtrahend, giving the result and
  its `Nat` value.
- `slice_get`, `vec_len_ok`, `vec_index_ok`: the generic Aeneas slice/`Vec`
  reductions — indexing a `Vec` through its slice view at a valid position and
  reading its `len` as a `Usize`. These were the missing `Vec`-index reduction
  lemmas.
- `dup_underflow`: short-stack DUP returns `ok {m with status := Underflow}`.
- `dup_success`: with enough stack, DUP appends the indexed word and advances
  the PC; the result decodes to `m.stack.val ++ [m.stack.val[len - (op-127)]]`.

Both are gated in `scripts/check-lean-proofs.sh` (EvmRef 1875 jobs, MpcRef 1858).

- `dup_body`: unfolds `evm_ref.step` to the `dup` call for a `DUPn` opcode,
  using `vec_index_ok` on the code and `if_pos`/`ite_eq_left` on the range
  guards.
- `reference_dup_underflow` / `reference_dup_exact`: the step-level DUP results
  (underflow returns `ok (.Underflow, {m with status := .Underflow})`; success
  pushes the duplicated word and returns `ok (.Running, m')`).

- SWAP side (same four layers): `swap_underflow`, `swap_success` (the extracted
  body exchanges the top word with the `n`-th word below it via the two mutable
  `Vec` index write-backs), `swap_body` (step unfolding), and
  `reference_swap_underflow` / `reference_swap_exact`.
- Supporting scalar/`Vec` lemmas: `uscalar_sub_val` (generalised `U8`
  subtraction), `slice_index_mut_eq` and `vec_index_mut_ok` (the mutable-index
  analogue of `vec_index_ok`: the `IndexMut` chain for a `Vec` through its slice
  view returns `ok (v.val[i], back)` with `(back y).val = v.val.set i.val y`).

Both sides are gated in `scripts/check-lean-proofs.sh` (EvmRef 1875 jobs,
MpcRef 1858).

## 5. Delivered (model bridge, DUP)

- `Guillotine.stack_getD`: the model's `s.stack.getD j 0` is `decodeWord` of
  the reference's `m.stack.val[j]` for in-range `j` (proved from `FrameMatch`).
- `Guillotine.dup_agreement`: for `DUP1..16`, both the short-stack underflow
  and the success case agree — the model charges `Gas.veryLow`, fails with
  `.stackUnderflow` when `s.stack.size < n`, and otherwise pushes
  `s.stack.getD (size - n) 0` and advances; the reference mirrors it and
  `FrameMatch` is preserved. Scope: `s.gas ≥ Gas.veryLow` and
  `s.stack.size < stackLimit` (no out-of-gas or stack-overflow divergence is
  claimed).

- `Guillotine.swap_agreement`: same shape for `SWAP1..16` — underflow when
  `s.stack.size < n + 1`, otherwise the exchange via `setIfInBounds` on the top
  and the `n`-th word below it, with `FrameMatch` preserved (via the
  `map_set_eq` helper relating `List.set` under `List.map`).

- `Guillotine.dup_out_of_gas` / `swap_out_of_gas`: below `Gas.veryLow` only
  the model rejects (`.outOfGas`) while the reference still returns an `ok`
  result (underflow or success) — the documented gas scope boundary.
- `CheckedBlock.prepend_dup` / `prepend_swap`: compose a successful DUP/SWAP
  step into a `CheckedBlock` trace, mirroring `prepend_pc`.

- `ThumbStackOps` (new module): the Thumb `op_dup`/`op_swap` handler effects on
  the abstract operand stack — `dupEffect`/`swapEffect` (status 3 with an
  unchanged stack when too short, otherwise append / exchange), the range
  arithmetic `dup_n_eq`/`swap_n_eq` matching `opcode - 0x7f` and `opcode - 0x8f`,
  the effect equations (`dup_underflow_effect`, `dup_success_effect`,
  `swap_underflow_effect`, `swap_success_effect`), and the reference agreement
  theorems `dup_agrees_short`/`dup_agrees_deep` and
  `swap_agrees_short`/`swap_agrees_deep`.

- Byte-memory level (`ThumbStackOps.ByteMemory`):
  - `dupMem` / `swapMem`: the `op_dup` single slot copy and the `op_swap` 3-step
    scratch round trip (`frame + 48`), as byte-memory effects;
  - `dupMem_at` / `dupMem_outside` / `dupMem_underflow`: the `dup` copy is a
    pointwise source→destination read and writes only its destination slot;
  - `copy_cycle`: the three-copy scratch round trip on pairwise-disjoint 32-byte
    slots (top → scratch, other → top, scratch → other) swaps the words and
    leaves the scratch holding the old top word;
  - `swapMem_at`: the pointwise `op_swap` exchange (top gets the `n`-th word,
    that slot gets the old top, scratch keeps the old top, nothing else moves);
  - `dupMem_stack` / `swapMem_stack`: both handlers preserve the live-stack
    relation `StackMatch` (with `dbl_set_getElem?` for the double-`set`
    exchange lookup);
  - `swapMem_underflow`: a short stack leaves memory untouched;
  - `dup_byte_agrees` / `dup_byte_agrees_deep` and
    `swap_byte_agrees_short` / `swap_byte_agrees_deep`: the byte-memory effect
    agrees with the extracted reference step in both branches, preserving
    `StackMatch` on exactly the stack shape the reference produces.

## 6. Open

- The frame-word loads (`[frame+28/32/36/48]`), the instruction decoder, and
  the `op_dup`/`op_swap` dispatch into `DONE` — the same seams the other handler
  modules leave open.
