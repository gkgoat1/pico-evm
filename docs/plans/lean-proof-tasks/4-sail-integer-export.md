# Export the Sail RV32 integer fragment

## 1. Where this task sits

Phase 4 — replace the all-module RV32D export in the proof check.

## 2. What the developer needs to know

- `scripts/export-sail-rv32.sh` pins Sail and sail-riscv.
- Upstream `M_insts` pulls in base-I execution via its dependencies.
- The export reuses upstream's RV32 platform configuration. It is an instruction fragment, not a standalone RV32IM hart configuration.

## 3. The workflow

1. Generate Lean from the upstream `M_insts` dependency closure.
2. Point the comparison and XOR bridges at the generated package.
3. Check the XOR clause without permitting floating-point axioms.

## 4. The test cases

| Case | Expected |
| --- | --- |
| Pinned generator in a fresh checkout | Integer export builds on the project Lean toolchain. |
| XOR and signed comparison bridges | Both pass the standard axiom allowlist. |
