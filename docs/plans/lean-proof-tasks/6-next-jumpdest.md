# Compose threaded NEXT with JUMPDEST

## 1. Where this task sits

Phase 6 — handler refinement. Connect a successful threaded dispatch to the JUMPDEST continuation and the extracted bytecode step.

## 2. What the developer needs to know

- `EvmRef/Verification/ThumbDispatch.lean` — threaded dispatch advances the bytecode and stream PCs separately.
- `EvmRef/Verification/ThumbStop.lean` — JUMPDEST reloads the tagged continuation from `evm_succ`.
- `EvmRef/Verification/StopRefinement.lean` — the extracted JUMPDEST step advances only the bytecode PC.

**Boundary:** The proof starts after the bounds check. The caller supplies the stream entry, literal and continuation slot, and separation from the frame store.

## 3. The workflow

1. Carry the dispatch store and memory-preservation result into JUMPDEST.
2. Match the new frame PC to the extracted reference PC without modular wraparound.
3. Check and audit the composed theorem.

## 4. The test cases

| Input | Expected |
| --- | --- |
| Tagged JUMPDEST entry and continuation | The handler transfers to the continuation and both bytecode PCs advance by one. |
| Read slots distinct from frame offset 84 | The frame write preserves the literal and continuation pointer. |
