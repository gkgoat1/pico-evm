# Relate the Thumb jump bitmap lookup to the Rust validator

## 1. Where this task sits

Phase 6 Handler equivalence — verify `evm_is_dest` against a populated destination bitmap.
This starts with resolved frame loads. Bitmap construction and threaded stream mapping are separate tasks.

## 2. What the developer needs to know

- `crates/evm-fw/asm/evm.S` — where do the bounds check, byte index, and bit mask come from?
- `EvmRef/Verification/ThumbJump.lean` — how are successful byte loads represented?
- `EvmRef/Verification/JumpScan.lean` — which table lookup already agrees with the extracted validator?

## 3. The workflow

1. Model the bounds check and the shift, mask and test operations.
2. Prove they read the bit at `target % 8` of byte `target / 8`.
3. Connect the lookup to the extracted validator for a matching bitmap.
4. Pin the source slice and run `scripts/check-lean-proofs.sh`.

## 4. The test cases

| Target | Expected |
| --- | --- |
| In bounds and marked in the bitmap | Return zero. |
| In bounds and not marked | Return status 6. |
| At or beyond code length | Return status 6 independently of the bitmap. |
