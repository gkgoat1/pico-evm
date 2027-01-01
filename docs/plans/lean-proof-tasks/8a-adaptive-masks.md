# Compose ideal opening privacy

## 1. Where this task sits

Phase 8a — ideal-triples interpreter privacy. Extend the gate lemma to a fixed schedule with adaptive inputs and fresh masks.

## 2. What the developer needs to know

- `MpcRef/Verification/IdealMasks.lean` — one gate.
- `MpcRef/Verification/Algebra.lean` — Beaver output.
- `docs/plans/lean-proof-stack.md` — leakage boundary.

**Run:** `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Read part 2 and restate the proof boundary.
2. Define bounded transcripts with queries depending on prior openings.
3. Prove reindexing against another strategy.
4. Audit the theorem's axioms and commit.

## 4. The test case

The observer sees the same openings after a bijection of fresh mask sequences.
