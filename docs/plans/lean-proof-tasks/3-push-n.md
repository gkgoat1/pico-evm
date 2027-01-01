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

## 4. Delivered (reference layer)

`EvmRef/Verification/PushImmediateReference.lean` (namespace
`PicoEvm.PushImmediate`) characterizes the extracted helper:

- `loopWord` — the word after `k` loop iterations (`32-n` leading zeros, the
  bytes read so far, `n-k` trailing zeros), with `loopWord_length`,
  `loopWord_zero`, `loopWord_at` (pointwise closed form) and `loopWord_succ`
  (one `List.set` advances `k`).
- `push_loop` — the extracted loop turns the zero word into `loopWord n`,
  proved by induction on `n - k`.
- `push_immediate_body` — the step dispatch reaches `push_immediate` for
  `0x61..0x7f` (range guards resolved as in `dup_body`).
- `reference_push_immediate` — on a present immediate, the step pushes the
  word with `stk.val = m.stack.val ++ [w]` and `pc = m.pc + n + 1`; on a
  truncated immediate it returns `Status.Invalid` without moving the PC.
  Requires `m.pc.val + (op.val - 95) + 1 ≤ Usize.max` for the PC arithmetic.

Three supporting facts proved along the way: `usixtyfour_le` (`64 ≤ Usize.max`,
via `System.Platform.numBits_eq`), `code_len_le`, and `Array.eq_iff` for word
equality. The `Vec`-vs-`Slice` comparison at the length check is bridged by an
explicit `hmk` biconditional rather than rewriting inside the do-block.

All three theorems are gated.

## 5. Delivered (model bridge)

In `EvmRef/Verification/Guillotine.lean` (namespace
`PicoEvm.Guillotine.PushModel`):

- `beVal_foldl` — the big-endian value `beVal` equals the left fold
  `bytesToNat` uses, over `Aeneas.Std.U8` bytes.
- `bytesToNat_readPadded` — the model's zero-padded immediate read is the same
  fold over `List.range n`.
- `beVal_loopWord` — the immediate word's value is that fold (zeros drop out).
- `push_loopValue` — the reference word decodes to
  `(Bytecode.readPush … n).toNat`, with a `Nat.mod_eq_of_lt` bound from the
  `256 ^ n ≤ 2 ^ 256` argument.
- `push_range_agreement` — full step agreement for `0x61..0x7f` when the `n`
  immediate bytes are present: both push the same word, the model charges
  `Gas.veryLow`, and both advance `n + 1`.
- `push_range_out_of_gas` — below `Gas.veryLow` only the model rejects; the
  reference still returns a step result.
- `CheckedBlock.prepend_push` — composes the range into checked traces.

Truncated immediates stay an intentional mismatch (model pads, reference and
firmware reject), so every theorem requires the immediate to be present.

## 6. Delivered (divergence theorems)

- `truncated_push_range_outcomes` — a truncated immediate is an intentional
  mismatch: the reference returns `Status.Invalid` at the unchanged PC while
  the model zero-pads the read, charges `Gas.veryLow`, and pushes the padded
  word with `pc + (n + 1)`.
- `push_range_overflow_agreement` — at the model's stack limit the model throws
  `stackOverflow` while the reference (uncapped) still appends the word.

Both are gated.

## 7. Open (model bridge)

- Firmware `op_push` Thumb composition (the loop, `evm_bzero`, `push_word`).

## 6. Reusable reductions

The `Vec`/`Slice` reduction lemmas in `StopRefinement` were `private`, so only
that module could use them: any other proof had to paste local copies. They are
now public (`slice_get`, `vec_len_ok`, `vec_index_ok`, `uscalar_sub_val`,
`u8_sub_val`, `vec_index_mut_ok`, `slice_index_mut_eq`), which is what the PUSH
immediate characterization below needs.


