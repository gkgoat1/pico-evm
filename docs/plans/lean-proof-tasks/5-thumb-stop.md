# Model the Thumb STOP handler

## 1. Where this task sits

Phase 5 — Thumb mnemonic semantics.
This is a first slice; unsupported behavior stays out of the claim.

## 2. What the developer needs to know

- `evm-fw/asm/evm.S` — STOP mnemonics and halt label.
- `formal-models.md` — bit-zero rule and literal-pool boundary.
- `docs/plans/lean-proof-stack.md` — the accepted proof boundary.

**Run:** Build the Lean fragment and check the source block matches it.

## 3. The workflow

1. Read part 2 and restate the boundary.
2. Implement the smallest checkable slice at that boundary.
3. Run the checks and record the remaining obligations.

## 4. The test case

MOVS writes zero and sets Z; BX rejects a cleared Thumb bit.
