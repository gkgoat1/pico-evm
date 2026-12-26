# Simulate a fixed number of ideal dealer rounds

## 1. Where this task sits

Phase 8a — ideal triples. Extend one-gate view privacy to a fixed public number of adaptive opening rounds.

## 2. What the developer needs to know

- `MpcRef/Verification/IdealDealer.lean` defines the dealer's five-word sample and each party's view.
- `MpcRef/Verification/IdealMasks.lean` supplies the fixed-length strategy and round types.
- `scripts/check-lean-proofs.sh` builds both packages and audits theorem dependencies.

Each round uses independent uniform dealer coins. The strategy may depend on all prior observations. This is not a guest-view theorem: it excludes branch, address, memory and transport disclosures.

## 3. The workflow

1. Show a single observed view is a bijective transformation of the dealer sample.
2. Show a complete adaptive transcript is a bijective transformation of the round samples.
3. Use the identity sampler on the view space as a simulator, and audit the result.

## 4. The test cases

| Case | Expected |
| --- | --- |
| Zero rounds | Empty transcript. |
| Fixed public number of adaptive rounds | A bijection couples the transcript to a strategy-independent uniform view sequence. |
