# Establish success of ordered jump validation

## 1. Where this task sits

Phase 6 Handler equivalence. Derive the successful validation outcome rather than assuming it at the threaded cutpoint.

## 2. What the developer needs to know

- `ThumbJump.lean` — which bytes does the target save change?
- `JumpScan.lean` — which matching bitmap bits lead to status zero?
- `ThreadImage.lean` — where does the threaded proof consume the validated result?
- Run `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Carry the bitmap relation across the disjoint target store.
2. Use it to show that a fitted instruction-start JUMPDEST passes validation and is reloaded.
3. Add the theorem to the axiom audit and commit.

## 4. The test cases

| Case | Expected |
| --- | --- |
| Fitted valid target and disjoint bitmap | Status zero; returned PC is the fitted target. |
| Adjacent target store and bitmap bytes | Bitmap bits remain unchanged. |
