# Verify Thumb byte-loop memory effects

## 1. Where this task sits

Phase 6 Handler equivalence — replace the projected zero and copy effects with checked loop bodies.
The routines start after the prologue and use non-wrapping byte addresses.

## 2. What the developer needs to know

- `crates/evm-fw/asm/arith.S` — in what order do the loops read and write bytes?
- `EvmRef/Verification/ThumbPush.lean` — which helper effects does the PUSH1 model project away?
- `scripts/check-thumb-stop.sh` — which exact source slices does the drift gate check?

## 3. The workflow

1. Model the byte stores and recursive loop steps.
2. Prove each byte in the zeroed range changes and all other bytes remain unchanged.
3. Prove a disjoint forward copy reads from the entry memory and preserves other bytes.
4. Check both mnemonic slices and audit the proofs with `scripts/check-lean-proofs.sh`.

## 4. The test cases

| Case | Expected at the helper boundary |
| --- | --- |
| Zero length | Memory is unchanged. |
| Nonzero clear | Each byte in the range becomes zero. |
| Disjoint forward copy | Each destination byte equals its source byte at entry. |
