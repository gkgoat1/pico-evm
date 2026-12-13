# Record the Sail RV32 export boundary

## 1. Where this task sits

Phase 4 — RV32 model adoption.
This is a first slice; unsupported behavior stays out of the claim.

## 2. What the developer needs to know

- `mpc-ref/src/rv32.rs` — guest restrictions.
- `lean-proof-stack.md` — Sail is the external ISA model.
- `docs/plans/lean-proof-stack.md` — the accepted proof boundary.

**Run:** Reproduce the pinned RV32 export when Sail is installed.

## 3. The workflow

1. Read part 2 and restate the boundary.
2. Implement the smallest checkable slice at that boundary.
3. Run the checks and record the remaining obligations.

## 4. The test case

Missing Sail reports a prerequisite, not a passing run.
