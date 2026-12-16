# Check the shared halt epilogue

## 1. Where this task sits

Phase 6 — Thumb handler equivalence. Extend the terminal path from halt entry to ABI return.

## 2. What the developer needs to know

- `crates/evm-fw/asm/evm.S` — `evm_halt`, `PRO`, and `EPI`.
- `EvmRef/Verification/ThumbStop.lean` — terminal handler entry and results.
- `EvmRef/Verification/StopRefinement.lean` — Rust STOP observation.

**Settled:** Model the mnemonic fragment, not the entire linked image.

**Run:** `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Restate the saved stack layout at halt entry.
2. Model the word store and aligned register restore.
3. Prove the returned status, register restoration, and stack delta.
4. Check the source and audit the proof's assumptions.

## 4. The test case

At a valid halt frame, store status at offset 80. Restore r4–r7 and return to the saved Thumb address.
