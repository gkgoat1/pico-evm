# Relate the threaded walk to EVM bytecode

## 1. Where this task sits

Phase 6 Handler equivalence. Model instruction starts using the runtime translator’s PUSH widths. Prove that filtering those starts for JUMPDEST gives the model scan.

## 2. What the developer needs to know

- `crates/evm-rt/src/machine.rs` — how does `materialize` choose the next byte offset?
- `JumpScan.lean` — how does the EVM scan skip immediate bytes?
- Run `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Read the producer and consumer, and identify the proof cutpoint.
2. Prove the relation for the projected model.
3. Add the theorem to the axiom audit and commit.

## 4. The test cases

Check PUSH0, skipped PUSH data, and a truncated PUSH.
