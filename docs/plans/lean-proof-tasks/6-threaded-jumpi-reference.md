# Connect taken threaded JUMPI to the Rust step

## 1. Where this task sits

Phase 6 Handler equivalence. Connect nonpaged dispatch to the extracted Rust step on the taken, valid-target path.

## 2. What the developer needs to know

- `StopRefinement.lean` — how does the extracted step consume its operands?
- `JumpScan.lean` — how does bytecode membership determine the Rust lookup result?
- `ThreadImage.lean` — which byte PC does Thumb save when dispatching the destination?
- Run `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Specialize the extracted Rust step to a fitting, valid destination and nonzero condition.
2. Relate the resulting Rust PC to the byte PC observed by threaded dispatch.
3. Audit the composed theorem and record its remaining cutpoints.

## 4. The test cases

| Case | Expected |
| --- | --- |
| A taken branch to a valid JUMPDEST | Rust advances to the destination and removes two operands. |
| Threaded dispatch of that destination | The frame PC is one past the Rust PC, because `NEXT` has already dispatched JUMPDEST. |
