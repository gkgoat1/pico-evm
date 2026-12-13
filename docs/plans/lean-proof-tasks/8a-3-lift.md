# Lift extracted register logic

## 1. Where this task sits

Phase 8a — interpreter correctness and privacy under ideal triples.
The existing Beaver proof is algebra-only; connect a real guest operation to its machine-level function.

## 2. What the developer needs to know

**Read first**

- `crates/mpc-ref/src/rv32.rs` — register XOR and encoding
- `MpcRef/Extraction/Funs.lean` — extracted register helpers
- `MpcRef/Verification/Algebra.lean` — XOR reconstruction

**Settled:** Keep OT refill out of this phase.

**Edges and seam:** Work in the MPC reference and its in-repo Lean package.

**Run:** `lake build` in the MPC proof package; inspect theorem axioms.

**Unknowns:** Count missing model links as open, not as proofs.

## 3. The workflow

1. Read part 2 and restate the task.
2. Write the specification for the extracted XOR path.
3. Prove reconstruction and encoding on the path.
4. Record the scope and the unmet privacy prerequisites.
5. Run the checks and commit the result.

## 4. The test cases

| Input | Expected |
| --- | --- |
| Any pair of input shares | Opened XOR of the input words |
| High input bytes are arbitrary | Only low 32 bits affect the result |
