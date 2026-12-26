# Prove ideal masking for one gate

## 1. Where this task sits

Phase 8a — interpreter correctness and privacy under ideal triples.
The gate view must hide its operand for either party before composing privacy.

## 2. What the developer needs to know

**Read first**

- `crates/mpc-ref/src/lib.rs` — local mask shares
- `MpcRef/Verification/Algebra.lean` — gate correctness
- `docs/plans/lean-proof-stack.md` — ideal-triples scope

**Settled:** Keep OT refill out of this phase.

**Edges and seam:** Work in the MPC reference and its in-repo Lean package.

**Run:** `lake build` in the MPC proof package; inspect theorem axioms.

**Unknowns:** Count missing model links as open, not as proofs.

## 3. The workflow

1. Read part 2 and restate the task.
2. Model the distribution of hidden masks by uniform finite samples.
3. Prove that conditioned on the visible share, masking permutes those samples.
4. State what the proof leaves outside the view.
5. Run the checks and commit the result.

## 4. The test cases

| Input | Expected |
| --- | --- |
| Equal visible share; different secrets | Same message law |
| Two fresh masks | Same joint opening law |
