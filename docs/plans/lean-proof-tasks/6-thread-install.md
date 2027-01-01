# Construct the projected threaded image

## 1. Where this task sits

Phase 6 Handler equivalence. Populate a stream and dense map in byte memory and establish the existing image relation. This is a final-image projection, not Rust write-order verification.

## 2. What the developer needs to know

- `ThreadImage.lean` — what must a producer establish for the dispatcher?
- `crates/evm-rt/src/machine.rs` — how does `materialize` lay out the image?
- Run `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Identify the ranges and which addresses each stage reads.
2. Prove the stated result for byte memory under explicit permissions.
3. Add it to the axiom audit and commit.

## 4. The test cases

A populated destination selects its stream word and gaps read as zero.
