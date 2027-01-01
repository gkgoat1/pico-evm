# Preserve RV32 signed branch behavior

## 1. Where this task sits

Phase 8a — interpreter correctness and privacy under ideal triples.
The guest decoder must match signed operand order before the ISA bridge.

## 2. What the developer needs to know

**Read first**

- `crates/mpc-ref/src/rv32.rs` — branch predicate and branch tests
- `MpcRef/Extraction/Funs.lean` — extracted predicates
- `docs/plans/lean-proof-stack.md` — guest-model boundary

**Settled:** Keep OT refill out of this phase.

**Edges and seam:** Work in the MPC reference and its in-repo Lean package.

**Run:** `cargo test -p mpc-ref`; `lake build` in the MPC proof package.

**Unknowns:** Count missing model links as open, not as proofs.

## 3. The workflow

1. Read part 2 and restate the task.
2. Add signed branch tests at `RvGuest::step`.
3. Fix a mismatch in the signed branch predicate.
4. Regenerate Hax output and build.
5. Run the checks and commit the result.

## 4. The test cases

| Input | Expected |
| --- | --- |
| BGE, −1 vs 0 | Fall through |
| BGE, 0 vs −1 | Take branch |
| BGE, equal | Take branch |
