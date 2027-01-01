# Prove correctness and view privacy for a public gate schedule

## 1. Where this task sits

Phase 8a — composition under ideal triples. Join the reconstruction and dealer-view proofs on one evolving register state.

## 2. What the developer needs to know

- `MpcRef/Verification/BitwiseCircuit.lean` proves the shared XOR and AND equations.
- `MpcRef/Verification/IdealDealer.lean` relates each honest local update to its dealer view.
- `scripts/check-lean-proofs.sh` checks the resulting theorem assumptions.

The schedule fixes each source and destination register. It does not model guest control flow, memory, or release of a clear output.

## 3. The workflow

1. Execute XOR and AND on shared registers and record the observer's AND views.
2. Prove reconstruction after every write, including when a later instruction reads a previous output.
3. Prove the transcript can be replayed from uniform samples independently of the secret inputs.

## 4. The test cases

| Case | Expected |
| --- | --- |
| XOR only | No dealer rounds. |
| AND of earlier gate outputs | The reconstructed word is the clear circuit result. |
| Same public schedule, different peer inputs | A bijection preserves the complete sequence of dealer views. |
