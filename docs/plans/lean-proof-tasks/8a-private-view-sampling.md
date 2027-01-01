# Reindex ideal coins as private AND incoming views

## Where this task sits

Phase 8a Ideal MPC. For fixed step inputs, give a bijection to the full incoming byte view. This is a distribution statement for one gate, not for runs conditioned on later disclosures.

## Read first

- `Rv32AndView.lean` — how does a private AND select operands and write back?
- `DealerBytes.lean` — how do modeled incoming messages and extracted output bytes agree?
- `IdealDealer.lean` — which coordinates can an observer sample?

The seam is `IdealDealer.viewEquiv`. The Rust reference stores both shares; the view is not a transport trace.

## Workflow

1. State the local replay contract at the seam.
2. Prove it from the existing gate and mask equations.
3. Run `scripts/check-lean-proofs.sh` and commit.

## Boundary case

A write to x0 still consumes a triple and produces gate messages, but the destination lane stays zero.
