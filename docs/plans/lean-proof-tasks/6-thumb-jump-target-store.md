# Model the saved jump target in byte mode

## 1. Where this task sits

Phase 6 Handler equivalence — add the scratch target store and reload to the byte-mode branch projection. The frame pointers are already loaded; the threaded jump map and helper ABI remain outside the model.

## 2. What the developer needs to know

- `crates/evm-fw/asm/evm.S` — `evm_take_jump` stores the fitting target at scratch+224 before validation.
- `ThumbJump.lean` — the byte-mode projection currently compares the target directly.
- `ThumbMemory.lean` — a little-endian load recovers the word at the preceding store.

## 3. The workflow

1. Model the write before bitmap validation and the reload on success.
2. Prove the same status and next PC when the target word does not overlap the bitmap.
3. Run `scripts/check-lean-proofs.sh` and commit.

## 4. The test cases

| Input | Expected |
| --- | --- |
| Zero condition or oversized target | No target word write. |
| Fitting but invalid target | Store the target and return status 6. |
| Fitting and valid target | Store and reload the target as the next PC. |
