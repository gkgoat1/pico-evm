# Carry ordered JUMPI through continuation and return

## 1. Where this task sits

Phase 6 Handler equivalence — run the checked `DONE` tail on the memory returned by the ordered byte-mode body. The jump map is assumed null; helper stack traffic is not modeled.

## 2. What the developer needs to know

- `ThumbJumpStack.lean` — `byteJumpiOrdered_eq` relates ordered loads to the resolved-input body.
- `ThumbJumpStack.lean` — `byteJumpiExitWrites` already consumes the resolved body's final bytes.
- `ThumbReturn.lean` — the tail selects the continuation or restores the caller.

## 3. The workflow

1. Bind the ordered body result into `finishJumpi` using its final byte memory.
2. Prove the resulting exit equals the resolved-input exit under the ordered-body premises.
3. Run `scripts/check-lean-proofs.sh` and commit.

## 4. The test cases

| Case | Expected |
| --- | --- |
| Successful ordered body | Observe the same continuation, PC and stack pointer as the resolved-input exit. |
| Rejected jump or underflow | Observe the same restored caller and status store on final memory. |
| Missing body read | No exit result. |
