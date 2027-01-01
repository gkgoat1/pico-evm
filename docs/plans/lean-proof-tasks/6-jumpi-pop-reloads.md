# Use frame-backed operand pops in byte-mode JUMPI

## 1. Where this task sits

Phase 6 Handler equivalence — combine the ordered `pop2` frame reads with the projected JUMPI body. Length and bitmap pointers remain supplied inputs.

## 2. What the developer needs to know

- `ThumbPop.lean` — `pop2FromFrame_eq` relates ordered reads to the height-store model.
- `ThumbJumpStack.lean` — the projected body tests the condition only after both pops succeed.
- `evm.S` — the handler reloads the scratch pointer before testing the condition.

## 3. The workflow

1. Prove a word disjoint from the height and operand writes survives `pop2`.
2. Run the ordered pops and condition-pointer reload in the projected body.
3. Relate the result to the existing decision and memory-write model.
4. Run `scripts/check-lean-proofs.sh` and commit.

## 4. The test cases

| Case | Expected |
| --- | --- |
| Successful pops with disjoint writes | Reload the original pointer and retain the checked branch and writes. |
| Short stack | Return underflow without the condition-pointer reload. |
