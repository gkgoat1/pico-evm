# Derive the public schedule from instruction words

## Where this task sits

Phase 8a Ideal MPC. Prove that a successful classification preserves all words in order and matches each word to its operation.

## Read first

- `Rv32LocalLogic.lean` — what does a validated schedule establish?
- `Rv32Immediate.lean` — which fields distinguish the immediate operations?
- `scripts/check-lean-proofs.sh` — how does the proof gate check the result?

## Workflow

1. State the relation between public words and their classification.
2. Prove the relation with no added axioms.
3. Run the proof gate and commit.

## Case

One unsupported word rejects the entire schedule.
