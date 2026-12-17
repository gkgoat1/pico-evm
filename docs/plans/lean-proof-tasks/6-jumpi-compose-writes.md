# Compose the projected JUMPI writes

## 1. Where this task sits

Phase 6 Handler equivalence — compose the height stores and target save after the frame loads and before `DONE`. Helper ABI and threaded mode remain out of scope.

## 2. What the developer needs to know

- `ThumbJumpStack.lean` — which separation premises preserve the decision after `pop2Store`?
- `ThumbJump.lean` — when does `byteJumpiSaveTarget` write to scratch+224?
- `scripts/check-lean-proofs.sh` — where is the composed claim audited?

## 3. The workflow

1. Run the target-save decision on the memory returned by `pop2Store`.
2. Prove it preserves the checked status and PC and exposes the final memory writes.
3. Run the proof audit and commit.

## 4. The test cases

| Case | Expected |
| --- | --- |
| Short stack | No target store; keep status 3 and the height after the attempted pops. |
| Untaken branch or oversized target | No target store; keep the previous decision. |
| Fitting target on a taken branch | Keep the previous decision and retain the target store, even if validation fails. |
