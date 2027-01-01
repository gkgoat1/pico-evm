# Couple private register AND helper views

## Where this task sits

Phase 8a Ideal MPC. With both public tests false, carry gate coupling through the input and output masks and consume exactly one triple.

## What to read

- `DealerBytes.lean` — which bytes and messages does the coupling preserve?
- `Rv32And.lean` — what does the extracted private path do?
- `scripts/check-lean-proofs.sh` — where do the new statements enter the axiom audit?

The seam is `and_regs`. The observer view is a projection of ideal execution, not a transport trace.

## Workflow

1. State the expected behavior at the extracted seam.
2. Compose the byte and gate proofs.
3. Run `scripts/check-lean-proofs.sh` and commit.
