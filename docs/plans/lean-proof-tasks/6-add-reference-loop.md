# Connect the ADD carry proof to the extracted Rust loop

## 1. Where this task sits

Phase 6 — handler equivalence. Connect the checked limb arithmetic to the complete reference word operation.
This connects values, not the firmware's memory, aliasing, register preservation, or ABI.

## 2. What the developer needs to know

- `crates/evm-ref/src/lib.rs` — where the carry and descending index are updated.
- `EvmRef/Verification/ThumbAdd.lean` — the proved per-byte agreement and modular word result.
- `scripts/check-lean-proofs.sh` — the axiom and assembly source-drift checks.

## 3. The workflow

1. Verify that the loop visits byte indices 31 through 0 with zero initial carry.
2. Relate the extracted loop to the list of paired bytes in its visitation order.
3. Prove that the full Rust result matches the arithmetic projection and audit the theorem.

## 4. The test cases

| Case | Expected |
| --- | --- |
| All input byte pairs | The entire extracted result agrees with the arithmetic loop. |
| All-ones word plus one | The 256-bit result is zero. |
