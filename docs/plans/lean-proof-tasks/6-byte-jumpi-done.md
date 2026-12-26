# Carry the byte-mode JUMPI result through DONE

## 1. Where this task sits

Phase 6 Handler equivalence — connect the projected JUMPI outcomes to continuation entry or interpreter return.
Resolved literals and the word-memory layout at `DONE` remain premises.

## 2. What the developer needs to know

- `ThumbJumpStack.lean` — which status, bytecode PC, and stack outcomes does the projected handler produce?
- `ThumbReturn.lean` — which saved words does the halt path read?
- `evm.S` — which continuation does byte-mode `DONE` select?

## 3. The workflow

1. Compose `DONE` with `evm_halt` for a nonzero status.
2. Relate each projected JUMPI outcome to the continuation or return path.
3. Add both results to `scripts/check-lean-proofs.sh` and run it.

## 4. The test cases

| Projected status | Expected |
| --- | --- |
| 0 | Reach the tagged continuation with the handler save area removed. |
| 6 | Return bad-jump status and restore the saved registers. |
| 3 | Return underflow status and restore the saved registers. |
