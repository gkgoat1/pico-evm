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

1. Read the helper and identify its limb state.
2. Write the arithmetic projection and independent word theorem.
3. Reuse the ADD body only after the projection has the same byte-memory contract.
4. Run `scripts/check-lean-proofs.sh` and commit.

## Current boundary

`MulReference.wrapping_mul_word` agrees with the low 256-bit EVM product;
`ThumbMulMemory.lowMem_reference_bytes` agrees byte-for-byte under scratch
separation; and `ThumbMulStack` models the successful/underflow stack body.
`ThumbMulStack.stackBody_agrees` now models the successful and underflow stack
body with a separate product buffer. `frameBodyFromFrame` records the ordered
frame-load seam and proves failed pops stop before MUL arithmetic or push-word
traffic. Ordered successful frame loads, product-buffer allocation, output push,
continuation/halt transfer, and the helper ABI remain to be proved.
