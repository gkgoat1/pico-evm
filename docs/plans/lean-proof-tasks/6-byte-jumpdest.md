# Compose byte dispatch with JUMPDEST

## 1. Where this task sits

Phase 6 Handler equivalence — reuse the checked byte dispatch tail and JUMPDEST handler.
This proof starts after opcode fetch and ends on entry to the continuation.

## 2. What the developer needs to know

- `evm.S` — which table entry and continuation does byte-mode JUMPDEST use?
- `EvmRef/Verification/ThumbDispatch.lean` — where are the old and incremented bytecode PCs kept?
- `EvmRef/Verification/StopRefinement.lean` — what does the extracted JUMPDEST step preserve?
- Run `scripts/check-lean-proofs.sh` to check the proof, source drift, and axiom footprint.

## 3. The workflow

1. Read the named sequences and restate the byte-mode relation.
2. Carry the dispatch memory-preservation result into the handler's two reads.
3. Relate the incremented dispatch PC to the extracted reference PC.
4. Audit the theorem and commit.

## 4. The test cases

| State at dispatch | Expected at the continuation |
| --- | --- |
| Fetched JUMPDEST, tagged table entry and continuation | The CPU reaches the continuation; the bytecode PC advances by one. |
| Read slots do not alias the frame store | The current bytecode PC is recorded at frame offset 84; other words are unchanged. |
