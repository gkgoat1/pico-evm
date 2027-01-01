# Compose ordered ADD frame reads

## Where this task sits

Phase 6 Thumb handler equivalence. Resolve scratch, cap, base and push height from the byte-backed frame while preserving required fields through the operand copies.

## Read first

- `ThumbAddMemory.lean` — what does the projected stack body already establish?
- `ThumbPop.lean` — how do copies and frame height stores compose?
- `crates/evm-fw/asm/evm.S` — which reads and writes occur before continuation?

## Workflow

1. State the successful-access or short-stack contract.
2. Prove the frame or error correspondence at the helper seam.
3. Run `scripts/check-lean-proofs.sh` and commit.

This slice leaves helper stack traffic, register restoration, and dispatch outside the model.
