# Carry triple consumption through extracted fetch

## Where this task sits

Phase 8a Ideal MPC. Prove that the bounded extracted fetch loop follows a successful trace of the program suffix, including runs that consume triples.

## Read first

- `Rv32XorFetch.lean` — what does a successful fetch iteration preserve?
- `Rv32LocalLogic.lean` — how does local register logic compose?
- `Rv32And.lean` — how does an AND step account for triple consumption?

The seam is the extracted guest runner. These are correctness results, not claims about transport or secret-dependent path selection.

## Workflow

1. State the expected behavior at the runner seam.
2. Compose the step equations, threading the returned triple slice.
3. Run `scripts/check-lean-proofs.sh` and commit.
