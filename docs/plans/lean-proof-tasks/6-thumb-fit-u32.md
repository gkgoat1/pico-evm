# Check the Thumb jump target decoder

## 1. Where this task sits

Phase 6 Handler equivalence — relate `evm_fit_u32` to the extracted jump target decoder.
This covers the byte reads and computed result, not the helper ABI or jump bitmap.

## 2. What the developer needs to know

- `crates/evm-fw/asm/evm.S` — how does the helper summarize the high bytes and assemble the low four?
- `EvmRef/Verification/StopRefinement.lean` — what does the extracted decoder return for each case?
- `EvmRef/Verification/ThumbJump.lean` — where are the successful byte-load assumptions stated?

## 3. The workflow

1. Model the high-byte OR loop and low-word shift and OR operations.
2. Relate the flag and address to the extracted decoder.
3. Pin the source slice and run `scripts/check-lean-proofs.sh`.

## 4. The test cases

| Word bytes | Expected |
| --- | --- |
| High bytes zero, low bytes `12 34 56 78` | Flag zero, accepted target `0x12345678`. |
| Any high byte nonzero | Flag one; the decoder rejects the target regardless of the low bytes. |
