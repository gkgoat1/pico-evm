# Prove the threaded image address layout

## 1. Where this task sits

Phase 6 Handler equivalence. Derive aligned, non-wrapping stream and map addresses from the contiguous runtime layout.

## 2. What the developer needs to know

- `ThreadImage.lean` — which addresses does the consumer use?
- `crates/evm-rt/src/machine.rs` — how does `materialize` lay out the image?
- Run `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Identify the ranges and which addresses each stage reads.
2. Prove the stated result for byte memory under explicit permissions.
3. Add it to the axiom audit and commit.

## 4. The test cases

The last stream word precedes the first map word.
