# Replay the public register AND paths

## Where this task sits

Phase 8a Ideal MPC. Given the selected public operand and its clear word, prove that the extracted step is locally replayable and leaves the pool intact.

## Read first

- `Rv32Immediate.lean` — how does ANDI encode each lane?
- `Rv32AndView.lean` — how does register writeback account for x0?
- `Rv32And.lean` — which public operand takes priority?

The Rust behavior stays unchanged. These proofs do not hide operand selection, its clear value, or execution timing.

## Workflow

1. State the view with the disclosure as an explicit input.
2. Prove it against the extracted helper or step.
3. Run `scripts/check-lean-proofs.sh` and commit.

## Boundary cases

When both sources are public, the left operand supplies the mask. A write to x0 is discarded, and a public AND can run with an empty pool.
