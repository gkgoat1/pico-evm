# Relate the ideal bitwise dealer to one-gate privacy

## 1. Where this task sits

Phase 8a — ideal triples. Connect the opening-mask lemma to the actual sample space of an ideal bitwise dealer.

## 2. What the developer needs to know

- `MpcRef/Verification/BitwiseCircuit.lean` defines valid XOR-shared triples.
- `MpcRef/Verification/IdealMasks.lean` proves a coupling when the hidden operand masks are uniform.
- `scripts/check-lean-proofs.sh` audits the dealer and view theorems.

The boundary is one honest bitwise AND gate. The decoder, ORAM, transport and OT refill are not part of this task.

## 3. The workflow

1. Define the five independent words sampled by an ideal dealer and prove that its triple reconstructs correctly.
2. Reindex those samples into the observer's three local shares and the peer's two operand shares.
3. For either observer, prove the local triple shares and incoming openings have identical laws for any peer inputs.

## 4. The test cases

| Input | Expected |
| --- | --- |
| Any dealer sample | The reconstructed product equals bitwise AND of the reconstructed operands. |
| Either observer and two peer inputs | A bijection preserves the observer's full triple share and both incoming openings. |
