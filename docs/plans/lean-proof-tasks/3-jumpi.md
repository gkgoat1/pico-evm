# Relate JUMPI to the initialized EVM model

## 1. Where this task sits

Phase 3 — compare the extracted JUMPI with the external model after the jump-target scan proof.

## 2. What the developer needs to know

- `StopRefinement.lean` proves the extracted stack pops and PC addition.
- `JumpScan.lean` relates the extracted target check to the initialized model lookup table.
- `Guillotine.lean` relates bytecode, PC, and operand stack.

## 3. The workflow

1. Show that the extracted condition scan computes the zero test on a reference word.
2. Prove the zero-condition path and the representable-target paths.
3. Audit the results, keeping any target decoding premises explicit.

## 4. The test cases

| Case | Expected |
| --- | --- |
| Zero condition | Pop both operands and advance without checking the target. |
| Nonzero condition and valid target | Pop both operands and jump. |
| Nonzero condition and invalid target | Halt with the corresponding invalid-jump outcome. |
