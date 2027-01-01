# Classify mixed register logic from public words

## 1. Where this task sits

Phase 8a Ideal MPC. Derive the schedule for XOR, XORI, ORI, ANDI, and register AND from the words alone. No classification of share values.

## 2. What to read

- `Rv32MixedLogic.lean` — what does the mixed runner require?
- `Rv32LocalLogic.lean` — which public words already classify?
- `DealerBytes.lean` — how does a dealer sample encode?

The extracted interpreter stays unchanged. This batch does not prove transport or run-level privacy.

## 3. Workflow

1. State the claim at the existing classifier, pool, or runner seam.
2. Check it against the encoding and extraction contracts.
3. Prove it and run `scripts/check-lean-proofs.sh`.

## 4. Boundary cases

The empty program needs no entries. A register AND adds one to the public reserve, even if its actual step takes a triple-free path.
