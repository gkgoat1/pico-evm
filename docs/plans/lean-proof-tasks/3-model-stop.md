# Import the independent EVM model

## 1. Where this task sits

Phase 3 — EVM model adoption. Connect the extracted STOP result to guillotine-mini without changing upstream semantics.

## 2. What the developer needs to know

- `crates/evm-ref/proofs/lean/evm-ref/lakefile.toml` — proof dependencies.
- `EvmSpec/Machine.lean` upstream — STOP and INVALID behavior.
- `EvmRef/Verification/StopRefinement.lean` — extracted STOP behavior.

**Run:** `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Read part 2 and restate the proof boundary.
2. Pin the Lake dependency.
3. Define state projections and prove STOP parity.
4. Audit the theorem's axioms and commit.

## 4. The test case

STOP runs with zero gas; preserve stack, code and PC.
