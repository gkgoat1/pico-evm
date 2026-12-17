# Relate byte-mode PUSH1 effects to the extracted step

## 1. Where this task sits

Phase 6 Handler equivalence — check the byte-mode `op_push` path specialized to PUSH1.
Start after dispatch. Model helper effects on the abstract stack, not their memory accesses or ABI.

## 2. What the developer needs to know

- `crates/evm-fw/asm/evm.S` — how do `op_push` and `push_word` handle missing input and a full stack?
- `crates/evm-fw/asm/arith.S` — what does `evm_bzero` do to the scratch word before the byte store?
- `EvmRef/Verification/StopRefinement.lean` — which reference theorems describe successful and truncated PUSH1?
- Run `scripts/check-lean-proofs.sh` for source drift, the build, and the axiom audit.

## 3. The workflow

1. Read the named slices and restate their observable effects.
2. Model the PUSH1 byte store, bounds check, and abstract push result.
3. Compare the successful and truncated branches to the extracted step.
4. Record the full-stack boundary and audit the named results.

## 4. The test cases

| Case | Expected at the cutpoint |
| --- | --- |
| Present immediate, available stack slot | Append 31 zero bytes followed by the immediate. |
| Missing immediate | Halt with invalid status and unchanged stack. |
| Present immediate, full stack | Firmware reports stack overflow. The Rust reference does not enforce this cap. |
