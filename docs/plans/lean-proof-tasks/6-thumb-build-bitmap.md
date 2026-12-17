# Verify construction of the Thumb jump bitmap

## 1. Where this task sits

Phase 6 Handler equivalence — establish the bitmap premise used by byte-mode JUMPI.
Start with resolved frame fields and a stable code view. This does not cover frame loads or helper ABI.

## 2. What the developer needs to know

- `crates/evm-fw/asm/evm.S` — `evm_build_jd` clears the bitmap, marks JUMPDEST, and skips PUSH immediates.
- `ThumbByteLoop.lean` — the clear loop preserves bytes outside its destination.
- `JumpScan.lean` — the EVM scan and populated bitmap relation.

## 3. The workflow

1. Model the instruction-width walk and bit store.
2. Prove the walk agrees with the EVM scan, including PUSH0 and truncated PUSH.
3. Compose byte clearing and marking to establish the populated bitmap relation.
4. Pin the source sequence and run `scripts/check-lean-proofs.sh`.

## 4. The test cases

| Code or memory | Expected |
| --- | --- |
| PUSH0 followed by JUMPDEST | Mark the next byte. |
| JUMPDEST byte inside PUSH data | Leave its bit clear. |
| Truncated PUSH | Stop the scan without marking payload. |
| Two destinations in one bitmap byte | Set both bits. |
