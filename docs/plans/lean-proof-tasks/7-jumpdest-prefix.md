# Compose a checked EVM instruction prefix

## 1. Where this task sits

Phase 7 — interpreter-level lifting. Prove both bytecode loops agree for a bounded JUMPDEST prefix followed by STOP.

## 2. What the developer needs to know

- `EvmRef/Verification/Guillotine.lean` — per-step frame and gas relation.
- `EvmRef/Verification/StopRefinement.lean` — extracted loop and terminal lemmas.
- `EvmSpec/Machine.lean` — independent bounded runner.

**Settled:** Preserve external-model gas. Do not claim equivalence for other instruction sequences.

**Run:** `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. State the code-prefix and Rust iterator preconditions.
2. Prove that one running reference step unfolds the loop once.
3. Induct on the prefix length and conclude a matching STOP result.
4. Audit the theorem and record the boundary.

## 4. The test case

For `n` JUMPDESTs followed by STOP, both runners stop after advancing `n` bytes. The model spends `n` gas.
