# Verify the extracted byte-loop cursor

## Where this task sits

Phase 8a Ideal MPC. Show the forward range yields its current index and increments once, or stops at the exclusive end. Read `CoreModels/Core/FunsPrologue.lean` and the `usize` checked addition model.

## Workflow

1. State the exact extracted result at the named boundary.
2. Prove it without new axioms.
3. Run `scripts/check-lean-proofs.sh` and commit.

## Case

At 27 in a range ending at 28, yield 27 and advance to 28; at 28, return no index.
