# Prove extracted LT/GT and their EVM model agreement

## 1. Where this task sits

Phase 3 — extend the single-frame word-opcode bridge to the unsigned comparison
opcodes LT (`0x10`, arity 2) and GT (`0x11`, arity 2).

## 2. Implementation and proof approach

- The reference adds `words_lt`, a forward scan over the 32 big-endian bytes
  that returns `true` on the first differing byte where `a[i] < b[i]`, `false`
  on the first where `a[i] > b[i]`, and `false` if the words are equal.
- `words_lt_loop_agrees` proves the extracted loop decides the comparison of the
  reversed-suffix values. The inductive step splits the reversed suffix value
  as `headValue + 256^(32 - n - 1) * byte` (`value_reverse_drop_step`), then
  `lt_of_lt_head` compares the head bytes because both tails are below
  `256^(32 - n - 1)`.
- `words_lt_agrees` carries the loop result to `AddReference.decode a <
  AddReference.decode b` through `BitVec.lt_def` and the decode-value boundedness.
- GT reuses the same loop with the operands swapped. The reference steps use the
  conditional-push bodies (`condPushBody`), and the two-pop underflow helper was
  rewritten as a flat disjunction with LT/GT included.

## 3. Delivered

- Reference: `reference_lt_exact`, `reference_gt_exact`,
  `reference_lt_underflow`, `reference_gt_underflow`.
- Model: `lt_agreement`, `gt_agreement`, `lt_underflow_agreement`,
  `gt_underflow_agreement`, `lt_out_of_gas`, `gt_out_of_gas`.
- Composition: `CheckedBlock.prepend_lt`, `CheckedBlock.prepend_gt`.
- Supporting: `words_lt_agrees`, `words_lt_loop_agrees`,
  `value_reverse_drop_step`, `lt_of_lt_head`.
- Tests: big-endian LT/GT results for both directions and both underflow shapes
  in `crates/evm-ref`.
- All new public theorems are included in `scripts/check-lean-proofs.sh`.

## 4. Scope

- The model rejects LT/GT below three gas; the reference has no gas meter and
  still executes them.
- These are extracted-Rust/EVM-model results. The firmware `evm_u256_lt` and
  `evm_u256_gt` loops and their handler composition remain separate Thumb
  obligations.
