# Preserve the threaded image through ordered jump validation

## 1. Where this task sits

Phase 6 Handler equivalence. The installed image must still match after the JUMPI operand copies and the target save.

## 2. What the developer needs to know

- `ThumbPop.lean` — which bytes can the two ordered pops change?
- `JumpScan.lean` — which store does a successful ordered validation leave behind?
- `ThreadImage.lean` — how does byte equality preserve the stream and dense map?
- Run `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Expose byte-level preservation for the two pops with height stores.
2. Use the ordered-pop equality and target-save result to track the final memory.
3. Transfer the initial image relation through the disjoint writes and audit the theorem.

## 4. The test cases

| Case | Expected |
| --- | --- |
| Pop and save ranges are disjoint from the image | The original stream and map remain valid. |
| Successful validation | The retained bitmap identifies an instruction-start JUMPDEST. |
