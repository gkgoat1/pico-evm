# Prove the successful ADD bytecode step

## 1. Where this task sits

Phase 3 — relate the Hax-extracted ADD step to the pinned EVM model. This follows the extracted word loop proof.

## 2. What the developer needs to know

- `EvmRef/Verification/AddReference.lean` — decode the Rust word result as modular addition.
- `EvmRef/Verification/StopRefinement.lean` — reason about Rust fetch, stack, and PC updates.
- `EvmRef/Verification/Guillotine.lean` — relate the two bytecode states via `FrameMatch`.

## 3. The workflow

1. Prove how popping acts on a stack ending in a known word.
2. Apply twice, then use the checked ADD word result and advance the PC.
3. Match the EVM model's stack and PC changes and its gas charge.
4. Run `scripts/check-lean-proofs.sh`. Underflow and Thumb memory and ABI remain separate.

## 4. The test cases

| Case | Expected |
| --- | --- |
| Prefix followed by two operands | Retain the prefix and replace the operands with their sum. |
| Maximum word plus one | The result word is zero. |
