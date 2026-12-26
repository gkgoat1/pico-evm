# Validate instruction boundaries for jump targets

## 1. Where this task sits

Phase 3 — align the extracted reference’s jump-target rule with the EVM model and firmware.

## 2. What the developer needs to know

- `crates/evm-ref/src/lib.rs` — taken JUMPI currently checks the target byte.
- `crates/evm-rt/src/thread.rs` — firmware marks only JUMPDEST instructions.
- `EvmSpec/Bytecode.lean` — the model skips PUSH immediates in its scan.

This slice fixes the reference rule. Agreement of the complete JUMPI step remains separate.

## 3. The workflow

1. Add a regression at `evm_ref::step` for a target in PUSH data.
2. Make target validation walk instruction boundaries.
3. Regenerate the Lean extraction and rerun the proof audit.

## 4. The test cases

| Case | Expected |
| --- | --- |
| Taken JUMPI to an instruction-start JUMPDEST | Jump. |
| Taken JUMPI to a byte inside PUSH data | Reject. |
| Untaken JUMPI | Advance without validating the target. |
