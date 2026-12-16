# Relate the first continuing EVM instruction

## 1. Where this task sits

Phase 3 — model agreement for an instruction that advances the bytecode PC.

## 2. What the developer needs to know

- `EvmRef/Verification/Guillotine.lean` — frame relation and opcode read.
- `EvmRef/Verification/StopRefinement.lean` — extracted dispatch lemmas.
- `EvmSpec/Machine.lean` — JUMPDEST advances one byte and charges gas.

**Run:** `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. State what JUMPDEST preserves and what it changes.
2. Prove that the extracted Rust step advances safely at an in-bounds byte.
3. Prove the external model advances the related state with sufficient gas.
4. Audit the finished theorem.

## 4. The test case

At an in-bounds JUMPDEST, keep code and stack, advance one byte, and charge one unit in the external model.
