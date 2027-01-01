# Next proof slices

## Phase 6 — JUMPDEST handler

- Read `evm.S` at `op_jumpdest`, `ThumbStop.lean` for Thumb target handling, and `Guillotine.lean` for bytecode progress.
- Model the literal load, indirect read of `evm_succ`, and Thumb branch. Keep the dispatch and memory premises explicit.
- Expected: the Thumb handler transfers control to the selected continuation and preserves flags. The bytecode models advance one byte.
- Check with `scripts/check-lean-proofs.sh` and extend the assembly drift check.

## Phase 8a — ideal bitwise gate programs

- Read `Algebra.lean` for a valid bitwise triple, `IdealMasks.lean` for opening privacy, and `rv32.rs` for register arithmetic.
- Prove reconstruction over a fixed, straight-line word circuit that consumes one triple at each AND. Keep this distinct from the Rust and Solidity interpreters.
- Expected: an input wire reconstructs its clear value; XOR and AND reconstruct their clear results; no triple is reused within an execution.
- Check with `scripts/check-lean-proofs.sh`.
