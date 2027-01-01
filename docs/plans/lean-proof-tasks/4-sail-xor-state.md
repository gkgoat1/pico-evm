# Relate Sail and Rust XOR register states

## 1. Where this task sits

Phase 4 — compose the checked register effects with the extracted Rust step.

## 2. What the developer needs to know

- `Rv32Xor.lean` gives the extracted step and exact register writeback.
- `SailXor.lean` relates register indices and proves the sequential Sail update.
- `RegisterLogic.lean` identifies the opened value of a Rust register share.

The relation covers all integer registers. It excludes fetch, the Sail PC update, and memory correspondence.

## 3. The workflow

1. Define a pointwise relation between Sail values and opened Rust registers.
2. Show Rust's x0 normalization preserves the relation.
3. Use the relation to supply both inputs and prove it holds after XOR.

## 4. The test cases

| Case | Expected |
| --- | --- |
| Source x0 | Both read zero. |
| Destination x0 | The architectural register file is unchanged. |
| Destination x1–x31 | Both update exactly that destination. |
