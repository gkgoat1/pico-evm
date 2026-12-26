# Reference PUSH2..PUSH32 and its remaining proof

## 1. Where this task sits

Phase 3 — the reference implemented only PUSH1 (`0x60`), while the firmware's
op table routes all of `0x60..0x7f` to `op_push` (`n = op - 0x5f`) and the
pinned model implements `0x60..0x7f` through `Bytecode.readPush`. `0x61..0x7f`
therefore fell through to `Status::Invalid` in the reference: a divergence bug,
fixed here.

## 2. Divergence and scope

- Firmware `op_push` (`evm.S:1048`) zeroes the 32-byte scratch word, fills the
  last `n` bytes at `scratch + 32 - n` with the `n` immediate bytes, then calls
  `push_word`; if the code runs out before `n` bytes are copied it returns
  status 2 (invalid).
- Model `EvmSpec.step` charges `Gas.veryLow`, pushes
  `Bytecode.readPush s.code s.pc n` (zero-padded on the right when the code ends
  early) and advances `n + 1`.
- Reference `push_immediate` now mirrors the firmware: `n = op - 0x5f`, invalid
  when `m.pc + n >= m.code.len()`, otherwise build the big-endian word with the
  immediate bytes right-aligned and advance `n + 1`.

Truncated immediates remain an intentional mismatch (firmware/reference reject,
model pads), exactly as already documented for PUSH1.

## 3. Delivered (this commit)

- `crates/evm-ref/src/lib.rs`: `0x61..=0x7f => push_immediate(m, op)` with the
  helper mirroring the firmware loop; Hax re-extracted (`push_immediate`,
  `push_immediate_loop`, `push_immediate_loop.body`).
- Tests: `push2_pushes_two_byte_immediate`, `push32_pushes_full_word`,
  `truncated_push_immediate_is_invalid` (29 evm-ref tests pass).
- Gate: still green (EvmRef 1876, MpcRef 1858).

## 4. Reusable reductions

The `Vec`/`Slice` reduction lemmas in `StopRefinement` were `private`, so only
that module could use them: any other proof had to paste local copies. They are
now public (`slice_get`, `vec_len_ok`, `vec_index_ok`, `uscalar_sub_val`,
`u8_sub_val`, `vec_index_mut_ok`, `slice_index_mut_eq`), which is what the PUSH
immediate characterization below needs.

## 5. Open

- `StopRefinement` reference theorem characterizing `push_immediate`: the
  extracted loop `push_immediate_loop` must be shown to fill
  `32 - n ... 32 - n + k` with `code[pc + 1 + i]` (a `List.replicate`/
  `List.set` characterization over `Aeneas.Std.Array.update > Array.set`).
- `Guillotine.push_agreement` against `Bytecode.readPush` for `0x61..0x7f`,
  with a `bytesToNat`/`readPadded` bridge, plus underflow/overflow/out-of-gas and
  `CheckedBlock.prepend_push` composition.
- Firmware `op_push` Thumb handler composition (loop + `evm_bzero` + `push_word`).
