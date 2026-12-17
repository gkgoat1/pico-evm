# Compose validation with jump-map routing

## 1. Where this task sits

Phase 6 Handler equivalence — run the jump-map lookup after a fitting target has been saved, validated, and reloaded. Helper stack traffic and map construction remain outside this proof.

## 2. What the developer needs to know

- `ThumbJump.lean` — `takeJumpFromFrame` implements the null-map specialization, while `routeJump` implements the lookup.
- `ThumbMemory.lean` — a disjoint aligned target store preserves the map pointer read.
- `evm.S` — routing runs only after successful validation.

## 3. The workflow

1. Share the validation prefix between the map-backed helper and the byte specialization.
2. Prove that a readable null pointer disjoint from the target save gives the previous byte result.
3. Run `scripts/check-lean-proofs.sh` and commit.

## 4. The test cases

| Case | Expected |
| --- | --- |
| Oversized or invalid target | Reject without reading the map. |
| Valid target and readable null map | Recover the validated byte PC. |
| Valid target and nonzero map | Use the existing checked word-table routing rule. |
