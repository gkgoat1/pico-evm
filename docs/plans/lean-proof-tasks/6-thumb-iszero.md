# Check the Thumb JUMPI condition scan

## 1. Where this task sits

Phase 6 Handler equivalence — verify the `evm_u256_iszero` body used by JUMPI.
The model starts at the condition bytes, after the stack pop and address calculation.

## 2. What the developer needs to know

- `crates/evm-fw/asm/arith.S` — the loop returns 0 on the first nonzero byte and 1 at the end.
- `EvmRef/Verification/StopRefinement.lean` — `reference_jumpi` branches on the extracted nonzero scan.
- `scripts/check-lean-proofs.sh` — the build and axiom gate.

## 3. The workflow

1. Model the early-exit loop over the bytes supplied by successful loads.
2. Prove its return agrees with the extracted branch condition for every word.
3. Pin the source loop in the drift check and run the proof audit.

## 4. The test cases

| Condition | Expected |
| --- | --- |
| All bytes zero | The helper returns 1; JUMPI does not consult its target. |
| Any byte nonzero | The helper returns 0; JUMPI checks its target. |
