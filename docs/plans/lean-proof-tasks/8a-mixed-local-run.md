# Compose bounded runs of local logic

## Where this task sits

Phase 8a Ideal MPC. Combine immediate logic and register XOR under the extracted public fetch loop.

## Read first

- `Rv32Immediate.lean` — how does exact writeback encode each lane?
- `Rv32XorClear.lean` — how do the reference and clear register files agree?
- `Rv32XorFetch.lean` — how does the bounded fetch loop advance?

## Workflow

1. State the agreement at the extracted boundary.
2. Prove the agreement and keep memory and secret control flow out of scope.
3. Register the theorem in `scripts/check-lean-proofs.sh` and run the gate.

## Case

A mixed sequence preserves the triple slice and reconstructs the clear final registers.
