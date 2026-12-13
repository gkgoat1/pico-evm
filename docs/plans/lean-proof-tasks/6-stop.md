# Relate STOP to extracted Rust

## 1. Where this task sits

Phase 6 — assembly handler equivalence.
This is a first slice; unsupported behavior stays out of the claim.

## 2. What the developer needs to know

- `evm-ref/src/lib.rs` — reference STOP state update.
- `evm-rt/src/limits.rs` — success is status zero.
- `docs/plans/lean-proof-stack.md` — the accepted proof boundary.

**Run:** Build the Lean STOP proof and check its axiom footprint.

## 3. The workflow

1. Read part 2 and restate the boundary.
2. Implement the smallest checkable slice at that boundary.
3. Run the checks and record the remaining obligations.

## 4. The test case

At running opcode 0, stack and model PC stay unchanged.
