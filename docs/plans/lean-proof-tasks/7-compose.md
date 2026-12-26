# State the limit of handler composition

## 1. Where this task sits

Phase 7 — interpreter-level lifting.
This is a first slice; unsupported behavior stays out of the claim.

## 2. What the developer needs to know

- `evm-fw/asm/evm.S` — dispatch, halt and resume boundaries.
- `lean-proof-stack.md` — goal of a whole-interpreter theorem.
- `docs/plans/lean-proof-stack.md` — the accepted proof boundary.

**Run:** Check that the STOP theorem states the cutpoints it models.

## 3. The workflow

1. Read part 2 and restate the boundary.
2. Implement the smallest checkable slice at that boundary.
3. Run the checks and record the remaining obligations.

## 4. The test case

The STOP proof ends at halt entry, not an ABI return.
