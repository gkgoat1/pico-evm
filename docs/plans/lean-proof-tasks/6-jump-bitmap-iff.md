# Identify exactly which targets pass bitmap validation

## 1. Where this task sits

Phase 6 Handler equivalence. Expose the Boolean bitmap check as membership in the EVM scan.

## 2. What the developer needs to know

- `JumpScan.lean` — what guarantees that an out-of-bounds offset cannot be in the scan?
- Run `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Read the destination-check and stream-entry proofs.
2. Prove the claim at the named cutpoint.
3. Add the theorem to the axiom audit and commit.

## 4. The test cases

An in-bounds marked start succeeds; a skipped PUSH byte or out-of-bounds target fails.
