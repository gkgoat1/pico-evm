# Verify the byte-mode end-of-code return

## 1. Where this task sits

Phase 6 — connect the byte dispatch bounds check to the ABI epilogue and the extracted EOF result.

## 2. What the developer needs to know

- `crates/evm-fw/asm/evm.S` — `evm_loop` checks `r7` against the length at frame+4 before fetch.
- `EvmRef/Verification/ThumbReturn.lean` — the aligned word-memory and saved-frame model.
- `EvmRef/Verification/StopRefinement.lean` — the extracted step stops at or past code length.

The projection covers the taken branch and observable return, not the fall-through, fetch, or intermediate flags.

## 3. The workflow

1. Verify the unsigned bounds check and the `movs r0,#0` fall-through into `evm_halt`.
2. Reuse the epilogue theorem to prove the exact return state.
3. Transfer the bounds check through the frame correspondence and audit the result.

## 4. The test cases

| Case | Expected |
| --- | --- |
| PC equals or exceeds code length | Return success without fetching or changing the saved bytecode PC. |
| PC is below code length | This projection rejects; the fetch path is outside its scope. |
