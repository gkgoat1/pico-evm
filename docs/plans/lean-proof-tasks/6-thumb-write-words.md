# Verify contiguous little-endian word stores

## 1. Where this task sits

Phase 6 Handler equivalence. Prove that a list of projected word stores preserves bytes outside its interval and reads back each word.

## 2. What the developer needs to know

- `ThumbMemory.lean` — what does one store change?
- `crates/evm-rt/src/machine.rs` — how does `materialize` lay out the image?
- Run `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Identify the ranges and which addresses each stage reads.
2. Prove the stated result for byte memory under explicit permissions.
3. Add it to the axiom audit and commit.

## 4. The test cases

First and last words round-trip; a byte outside the interval is unchanged.
