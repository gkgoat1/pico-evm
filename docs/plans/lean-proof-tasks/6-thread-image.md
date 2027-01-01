# Specify the projected threaded image

## 1. Where this task sits

Phase 6 Handler equivalence. Relate the stream and dense map to the same walk. Keep aligned allocations and handler addresses explicit premises.

## 2. What the developer needs to know

- `crates/evm-rt/src/machine.rs` — what do the stream and map store for each start?
- `ThumbJump.lean` — how does the map read select a stream address?
- Run `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Read the producer and consumer, and identify the proof cutpoint.
2. Prove the relation for the projected model.
3. Add the theorem to the axiom audit and commit.

## 4. The test cases

A jump destination looks up its stream word; an immediate byte has a zero map entry.
