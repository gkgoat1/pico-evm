# Scope the next BINOP: Thumb MUL

## Where this task sits

Phase 6 Thumb handler equivalence. ADD now has projected byte, stack, frame, continuation and halt proofs. MUL is the next shared `evm_binop` handler, but its arithmetic loop is a larger new model.

## Read first

- `crates/evm-fw/asm/arith.S` — what does `evm_u256_mul` delegate to?
- `crates/evm-ref/src/lib.rs` — what byte order and modular result does `wrapping_mul` use?
- `ThumbAddMemory.lean` — which stack-body and frame seams can MUL reuse?

## Settled

- Reuse the verified `evm_binop` stack and tail projections.
- The full extracted Rust MUL word contract and projected Thumb writeback are now proved.
- Do not claim the firmware handler until stack allocation, helper ABI, and `evm_binop` composition are proved.
- Keep any carry/partial-product bound explicit.

## Workflow

The shared `push_word` helper is the next seam for both ADD and MUL: the projected
`pushFromFrame`/`push1Effect` models the slot address, capacity check, copy, and height
increment. The model’s PUSH1 stack-overflow boundary is recorded in
`Guillotine.push1_overflow_agreement` (firmware 128 words vs. model 1024).

1. Read the helper and identify its limb state.
2. Write the arithmetic projection and independent word theorem.
3. Reuse the ADD body only after the projection has the same byte-memory contract.
4. Run `scripts/check-lean-proofs.sh` and commit.

## Current boundary

`MulReference.wrapping_mul_word` agrees with the low 256-bit EVM product;
`ThumbMulMemory.lowMem_reference_bytes` agrees byte-for-byte under scratch
separation. `ThumbMulStack` matches the resolved stack body to Rust.
`frameBodyFromFrame_eq` resolves the ordered frame loads, both pop height stores,
and the final push height store. A failed pop never reaches multiplication or the
push projection. `ordered_success` matches the full live stack to Rust and relates
the resulting height to its frame word. `ThumbMulAbi.layout` puts the product
buffer 96 bytes below handler entry SP and the deepest call 152 bytes below it.
`ThumbMulAbi.wrapper_save_bounds` and `frames_disjoint` fix the abutment of the wrapper and
`evm_binop` frames, and `call_words_survive` shows product writes cannot disturb the two saved
words read back at `callSp`. `ThumbMulExit` checks the continuation and halt from the ordered
body’s final memory.
The resolved literals and saved words are premises. `wrapper_returns` checks the
wrapper’s saves and restores around the projected arithmetic. The shared
`ThumbPushWord` contract covers the final `push_word` call for both ADD and MUL:
full returns status 4 unchanged, otherwise it copies into `base + 32*height` and
stores the incremented height, and `pushWordView_eq_pushFromFrame` shows the
ordered form the handlers use is that same helper. Nested helper stack effects
and instruction-level composition remain open.
