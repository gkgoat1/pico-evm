# Prove the explicit INVALID handler

## 1. Where this task sits

Phase 6 — Thumb handler equivalence. Reuse the STOP mnemonic model for the explicit `0xfe` path.

## 2. What the developer needs to know

- `crates/evm-fw/asm/evm.S` — `op_invalid`.
- `crates/evm-ref/src/lib.rs` — request-free invalid halt.
- `crates/evm-rt/src/limits.rs` — the status ABI.

**Run:** `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Read part 2 and restate the proof boundary.
2. Parameterize the common halt sequence.
3. Prove the result and extend the source drift check.
4. Audit the theorem's axioms and commit.

## 4. The test case

At a dispatched `0xfe` instruction, return status 2 at halt entry.
