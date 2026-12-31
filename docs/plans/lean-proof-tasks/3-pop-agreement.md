# Prove extracted POP and its EVM model agreement

## 1. Where this task sits

Phase 3 — extend the single-frame word-opcode bridge to POP (`0x50`, arity 1).

## 2. Implementation and proof approach

- The reference gains a POP arm that pops one word, discards it, and advances `pc`
  by one; a short stack sets `status = Underflow` and leaves `pc` unchanged.
- `StopRefinement.reference_pop_exact` reuses `pop_last` and `pc_add` to relate the
  extracted arm to the pre-state with the top word removed.
  `reference_pop_underflow` uses `pop_empty`.
- `Guillotine.pop_agreement` shows both interpreters drop the top word, charge the
  model's `Gas.base` (2) on the model side only, and advance the PC by one.
  `pop_out_of_gas` documents the gas asymmetry and `pop_underflow_agreement` shows
  the shared underflow report. `CheckedBlock.prepend_pop` composes POP into traces.

## 3. Delivered

- Reference: `reference_pop_exact`, `reference_pop_underflow`.
- Model: `pop_agreement`, `pop_underflow_agreement`, `pop_out_of_gas`.
- Composition: `CheckedBlock.prepend_pop`.
- Tests: discard and underflow cases in `crates/evm-ref`.
- All new public theorems are included in `scripts/check-lean-proofs.sh`.

## 4. Scope

- The model charges `Gas.base` and enforces its 1024-word stack limit; the reference
  has no gas meter and no stack cap.
- These are extracted-Rust/EVM-model results. The firmware `op_pop` handler and
  its Thumb model are now delivered in `ThumbPopHandler.lean`:
  `pop_success_to_continuation` composes the frame-backed single pop with `DONE`
  and `reference_pop_exact`; `pop_underflow_to_halt` joins the empty-stack body,
  status-3 halt entry, and `reference_pop_underflow`.
