# Compose checked conditional branches through STOP

## 1. Where this task sits

Phase 7 Loop composition — reuse the Phase 3 EVM model theorem for successful JUMPI steps.
The result covers bounded bytecode runners, not Thumb dispatch or program termination.

## 2. What the developer needs to know

- `EvmRef/Verification/Guillotine.lean` — what premises make the JUMPI step agree?
- `EvmRef/Verification/StopRefinement.lean` — how does the extracted runner advance its fuel iterator?
- `scripts/check-lean-proofs.sh` — where are the trace constructors audited?

## 3. The workflow

1. Read the step theorem and restate the composition claim.
2. Add a constructor for a successful JUMPI followed by a checked suffix.
3. Audit the constructor with `scripts/check-lean-proofs.sh`.

## 4. The test cases

| Case | Expected at the checked-suffix boundary |
| --- | --- |
| Zero condition | Select `pc + 1`, regardless of target word. |
| Nonzero condition and valid destination | Select the destination, including a backward address. |
