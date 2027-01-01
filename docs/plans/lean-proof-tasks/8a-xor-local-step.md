# Carry lane-local XOR through the extracted step

## 1. Where this task sits

Phase 8a Ideal MPC. Propagate the exact result through decode, x0 normalization, and writeback.

## 2. What the developer needs to know

- `Rv32Xor.lean` — which operations run before and after XOR?
- The proof covers register XOR only, not memory traffic, transport, or secret control flow.
- Run `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Identify the existing extracted operation and its projection.
2. Prove the exact local outcome.
3. Add the result to the axiom audit and commit.

## 4. The test cases

x0 is canonical zero and the triple cursor does not move.
