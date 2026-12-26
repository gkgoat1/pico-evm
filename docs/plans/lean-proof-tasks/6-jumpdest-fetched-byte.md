# Identify the byte at a validated destination

## 1. Where this task sits

Phase 6 Handler equivalence. Expose the scan’s guarantee that a validated destination is in bounds and contains `0x5b`.

## 2. What the developer needs to know

- `JumpScan.lean` — what does `scan_hit` already prove?
- `ThreadImage.lean` — which semantics does the current bridge relate?
- `scripts/check-lean-proofs.sh` — which theorems does the gate audit?

## 3. The workflow

1. Identify the start and end states and restate the claim.
2. Prove the claim using the existing destination and handler lemmas.
3. Run `scripts/check-lean-proofs.sh` and commit.

## 4. The test cases

A marked opcode can be fetched as `0x5b`; an out-of-bounds PC cannot be marked.
