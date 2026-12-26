# Establish the Thumb saved-frame layout at entry

## 1. Where this task sits

Phase 6 Handler equivalence — connect `PRO` to the existing `evm_halt` return proof.
The proof uses aligned word memory. It does not cover the interpreter body or establish memory permissions.

## 2. What the developer needs to know

- `crates/evm-fw/asm/evm.S` — which registers does `PRO` save, and in what order?
- `EvmRef/Verification/ThumbReturn.lean` — which saved slots and separation does `haltReturn_correct` need?
- `scripts/check-thumb-stop.sh` — how does the source gate pin macro bodies?

## 3. The workflow

1. Model the save of five registers and the four-byte padding.
2. Show the resulting frame establishes the epilogue's saved-slot relation.
3. Compose `PRO` and the halt path, with the preservation premise across intervening work explicit.
4. Validate with `scripts/check-lean-proofs.sh` and commit.

## 4. The test cases

| Case | Expected |
| --- | --- |
| Aligned entry stack pointer | `PRO` reserves 24 bytes and saves `r4`–`r7` and LR. |
| Saved slots distinct from the status store | Halt restores the saved registers and original stack pointer. |
| Store outside the save area | `PRO` leaves that word unchanged. |
