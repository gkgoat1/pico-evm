# Preserve reconstruction across the mask

## Where this task sits

Phase 8a Ideal MPC. Connect the mask result to `RegisterLogic.low32_pair_correct` and the private register AND path. The Beaver byte-loop correspondence remains separate.

## Workflow

1. State the exact extracted result at the named boundary.
2. Prove it without new axioms.
3. Run `scripts/check-lean-proofs.sh` and commit.

## Case

Masking either input does not change its reconstructed RV32 word.
