# Check end-of-code and truncated PUSH1 semantics

## 1. Where this task sits

Phases 3 and 7 — reference-to-model agreement and loop exits. Check implicit STOP and state the precise exception to PUSH1 parity.

## 2. What the developer needs to know

- `crates/evm-ref/src/lib.rs` — the reference stops at end of code and rejects a missing immediate.
- `EvmRef/Verification/StopRefinement.lean` — extracted terminal steps and the runner.
- `EvmRef/Verification/Guillotine.lean` — frame correspondence with the EVM model.

**Boundary:** These are bytecode runner results. They do not cover firmware fetch or return.

## 3. The workflow

1. Prove end-of-code STOP directly on the extracted step and runner.
2. Compare it to the model's implicit STOP with positive fuel.
3. Prove the two PUSH1 outcomes when its immediate is missing. Audit both results.

## 4. The test cases

| Case | Expected |
| --- | --- |
| PC at or beyond code length, positive fuel | Both runners STOP. |
| PUSH1 is the last byte | Pico reports INVALID; the model pushes zero if gas and stack space permit. |
