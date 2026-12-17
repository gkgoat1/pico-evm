# Bridge XOR decoding to Sail

## 1. Where this task sits

Phase 4 — give both interpreters the same 32-bit XOR instruction.

## 2. What the developer needs to know

- `Rv32Xor.lean` defines the valid XOR bit pattern and the extracted register fields.
- `LeanRV32IM/MextInsts.lean` contains the generated decoder and execution clauses.
- `SailXor.lean` compares execution results assuming matching source reads.

This task binds those reads and the write to decoded register indices. It does not verify register state or fetch.

## 3. The workflow

1. Derive Sail's bit slices from the extracted XOR predicate.
2. Reduce the generated decoder on those slices.
3. Compose decoding and XOR execution, then audit the result.

## 4. The test cases

| Given | Expected |
| --- | --- |
| Any legal XOR bit pattern | Sail decodes XOR with the same three register indices. |
| Matching source reads at the decoded indices | Sail retires and writes the opened Rust result. |
