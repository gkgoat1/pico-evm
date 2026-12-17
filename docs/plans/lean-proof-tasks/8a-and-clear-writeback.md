# Relate AND writeback to the whole clear register file

## 1. Where this task sits

Phase 8a Ideal MPC. Use a shared clear binary-operation model to transfer operand reconstruction and writeback.

## 2. What the developer needs to know

- `Rv32And.lean` — which helper outcomes determine instruction writeback?
- `Rv32XorClear.lean` — how does reconstruction model the x0 reset?
- `scripts/check-lean-proofs.sh` — where do the new theorems enter the axiom audit?
- Keep the flag and dealer premises explicit. This task does not prove privacy.

## 3. The workflow

1. Identify the extracted step and the clear-register postcondition.
2. Prove the claim, including the unused triple slice.
3. Run `scripts/check-lean-proofs.sh` and commit.

## 4. The test cases

An x0 destination stays zero while other registers are preserved.
