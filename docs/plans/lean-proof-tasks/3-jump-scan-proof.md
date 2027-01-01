# Prove the extracted jump-target scan agrees with the EVM model

## 1. Where this task sits

Phase 3 — relate the extracted boundary check to the independent PUSH-aware bytecode scan.

## 2. What the developer needs to know

- `EvmRef/Extraction/Funs.lean` — the extracted `is_jumpdest` checks the byte before walking instruction starts.
- `EvmSpec/Bytecode.lean` — `scan` processes every byte using a countdown for PUSH data.
- `EvmRef/Verification/Guillotine.lean` — the frame relation already equates the bytecode lists.

## 3. The workflow

1. Relate the extracted width calculation to the model’s immediate size.
2. Prove the jump-target loop agrees with the bytewise scan.
3. Audit the resulting predicate theorem independently of JUMPI execution.

## 4. The test cases

| Target | Expected |
| --- | --- |
| JUMPDEST at an instruction start | Accepted by both predicates. |
| JUMPDEST byte within a PUSH immediate | Rejected by both predicates. |
| Beyond the end of the code | Rejected by both predicates. |
