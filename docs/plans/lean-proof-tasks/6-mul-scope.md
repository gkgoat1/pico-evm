# Scope the next BINOP: Thumb MUL

## Where this task sits

Phase 6 Thumb handler equivalence. ADD now has projected byte, stack, frame, continuation and halt proofs. MUL is the next shared `evm_binop` handler, but its arithmetic loop is a larger new model.

## Read first

- `crates/evm-fw/asm/arith.S` — what does `evm_u256_mul` delegate to?
- `crates/evm-ref/src/lib.rs` — what byte order and modular result does `wrapping_mul` use?
- `ThumbAddMemory.lean` — which stack-body and frame seams can MUL reuse?

## Settled

- Reuse the verified `evm_binop` stack and tail projections.
- Do not claim MUL until the full helper loop has a word-level contract.
- Keep any carry/partial-product bound explicit.

## Workflow

1. Read the helper and identify its limb state.
2. Write the arithmetic projection and independent word theorem.
3. Reuse the ADD body only after the projection has the same byte-memory contract.
4. Run `scripts/check-lean-proofs.sh` and commit.
