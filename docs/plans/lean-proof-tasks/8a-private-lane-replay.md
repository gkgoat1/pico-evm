# Compute private AND lane from an incoming view

## Where this task sits

Phase 8a Ideal MPC. Replay the outgoing messages and resulting masked lane using only the observer’s normalized operand lanes and one incoming view per byte.

## Read first

- `Rv32AndView.lean` — how does a private AND select operands and write back?
- `DealerBytes.lean` — how do modeled incoming messages and extracted output bytes agree?
- `IdealDealer.lean` — which coordinates can an observer sample?

The seam is `replayPrivateLane`. The Rust reference stores both shares; the view is not a transport trace.

## Workflow

1. State the local replay contract at the seam.
2. Prove it from the existing gate and mask equations.
3. Run `scripts/check-lean-proofs.sh` and commit.

## Boundary case

A write to x0 still consumes a triple and produces gate messages, but the destination lane stays zero.
