# Prove the threaded NEXT dispatch tail

## 1. Where this task sits

Phase 6 — dispatch refinement. Model the path after `evm_ensure_pc` and the taken-path bounds check in `evm_next`.

## 2. What the developer needs to know

- `crates/evm-fw/asm/evm.S` — the threaded load uses `r7`; the bytecode PC is at frame offset 84.
- `EvmRef/Verification/ThumbDispatch.lean` — the shared word-memory model and the byte-mode counterpart.
- `scripts/check-thumb-stop.sh` — source drift check, not a decoder or assembler proof.

**Boundary:** This does not prove stream construction, the counter update, `evm_ensure_pc`, or the bounds check.

## 3. The workflow

1. Model the independent stream and bytecode PC updates and the tagged branch.
2. Prove the target, increments, frame write, and preservation of other word slots.
3. Gate the modeled sequence against the source and audit the theorem.

## 4. The test cases

| Input | Expected |
| --- | --- |
| Tagged entry with a readable aligned stream slot | Stream PC advances by four; frame bytecode PC advances by one. |
| Entry with bit zero clear | The model rejects the branch. |
