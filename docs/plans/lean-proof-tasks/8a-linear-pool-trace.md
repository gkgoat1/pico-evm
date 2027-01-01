# Track triple slices through a linear run

## Where this task sits

Phase 8a Ideal MPC. Define a successful instruction trace that threads the returned triple slice and records each wrapping PC increment. Prove that the supplied-word runner follows it.

## Read first

- `Rv32XorFetch.lean` — what does a successful fetch iteration preserve?
- `Rv32LocalLogic.lean` — how does local register logic compose?
- `Rv32And.lean` — how does an AND step account for triple consumption?

The seam is the extracted guest runner. These are correctness results, not claims about transport or secret-dependent path selection.

## Workflow

1. State the expected behavior at the runner seam.
2. Compose the step equations, threading the returned triple slice.
3. Run `scripts/check-lean-proofs.sh` and commit.
