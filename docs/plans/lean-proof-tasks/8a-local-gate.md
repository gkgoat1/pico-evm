# Connect a dealer view to the local AND gate update

## 1. Where this task sits

Phase 8a — ideal triples. Show that the observer's modeled view contains enough to reconstruct its own gate messages and result share.

## 2. What the developer needs to know

- `MpcRef/Verification/IdealDealer.lean` supplies the local triple and the peer's masked openings.
- `MpcRef/Verification/BitwiseCircuit.lean` specifies the shared AND result.
- `scripts/check-lean-proofs.sh` audits the gate reconstruction and view theorems.

This covers one honest gate, with no final clear output released as part of the view.

## 3. The workflow

1. Derive the observer's sent messages and output share from its known input and the sampled view.
2. Check both output shares against the circuit's AND gate.
3. Reconstruct the clear word from the two outputs and audit the proofs.

## 4. The test cases

| Given | Expected |
| --- | --- |
| Same observed view and local input | Same sent messages and local output share. |
| Both parties' honest views | Their output shares XOR to the clear AND. |
