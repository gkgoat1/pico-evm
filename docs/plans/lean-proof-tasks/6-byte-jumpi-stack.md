# Compose the byte-mode JUMPI operand and branch effects

## 1. Where this task sits

Phase 6 Handler equivalence — connect projected `pop2` and byte-mode JUMPI. Start after dispatch and frame loads; finish before `DONE`.

## 2. What the developer needs to know

- `ThumbPop.lean` — which addresses change, and what appears in scratch?
- `JumpScan.lean` — what bitmap relation does the branch proof require?
- `StopRefinement.lean` — what does Rust return on a short stack?

## 3. The workflow

1. Define the projected handler result from the pop and branch results.
2. Carry bitmap correctness across the scratch writes.
3. Match success, bad target, and underflow to the extracted step.
4. Run `scripts/check-lean-proofs.sh` and commit.

## 4. The test cases

| Input | Expected |
| --- | --- |
| Both operands present | Check the condition and, if taken, the target using the copied bytes. |
| Empty or singleton stack | Report underflow without consulting the target. |
