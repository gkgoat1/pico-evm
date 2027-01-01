# Simulate a party’s RV32 XOR register view

## 1. Where this task sits

Phase 8a Ideal MPC. Prove the full register-file projection depends only on the party’s input lanes and instruction.

## 2. What the developer needs to know

- `Rv32Xor.lean` — how do array updates project to each party?
- The proof covers register XOR only, not memory traffic, transport, or secret control flow.
- Run `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Identify the existing extracted operation and its projection.
2. Prove the exact local outcome.
3. Add the result to the axiom audit and commit.

## 4. The test cases

Changing the other party’s register shares does not change this party’s projected writeback.
