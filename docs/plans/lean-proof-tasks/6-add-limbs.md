# Prove the ADD carry invariant

## 1. Where this task sits

Phase 6 — Thumb handler equivalence. Verify the arithmetic of the byte loop in `evm_u256_add`.

## 2. What the developer needs to know

- `crates/evm-fw/asm/arith.S` — loads two bytes, adds carry, masks, then shifts.
- `crates/evm-ref/src/lib.rs` — reference byte arithmetic and big-endian layout.
- `scripts/check-lean-proofs.sh` — check the Lean result and audit its axioms.

**Boundary:** Start with loaded bytes and an incoming carry. Memory aliasing and the ABI are separate.

## 3. The workflow

1. Model the two adds, low-byte mask and high-byte shift.
2. Prove one limb preserves the exact sum and keeps carry at most one.
3. Lift to the little-endian order in which the big-endian loop visits bytes.
4. Check the arithmetic instruction sequence against source, run Lean and commit.

## 4. The test cases

| Inputs | Expected |
| --- | --- |
| `255`, `0`, carry `1` | Low byte `0`, carry `1`. |
| 32 limbs with zero initial carry | Low 256 bits and the final carry reconstruct the exact sum. |
