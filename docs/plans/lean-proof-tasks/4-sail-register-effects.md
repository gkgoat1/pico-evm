# Verify Sail integer register effects

## 1. Where this task sits

Phase 4 — replace assumptions about Sail register reads and writes with the sequential interpreter's behavior.

## 2. What the developer needs to know

- Generated `Regs.lean` defines `rX_bits` and `wX_bits`.
- Sail's `ArchSemSequential.lean` stores typed registers and interprets their effects.
- `SailXor.lean` gives the instruction's read-read-write behavior.

The proof starts at the execution clause. It does not cover fetch, retirement PC updates, or Rust state refinement.

## 3. The workflow

1. Define the integer-register view of Sail's sequential state.
2. Prove the generated reads and writes use that view for all 32 register indices.
3. Apply both rules to XOR and audit the result.

## 4. The test cases

| Given | Expected |
| --- | --- |
| Source x0 | Read zero without a stored x0 cell. |
| Destination x0 | Discard the write. |
| Destination x1–x31 | Write the XOR result to precisely that register. |
