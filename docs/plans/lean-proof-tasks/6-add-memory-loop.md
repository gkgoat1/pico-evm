# Verify ADD loads and stores

## Where this task sits

Phase 6 Thumb handler equivalence. Project the descending ADD byte loop and prove that each load sees the entry operands when earlier stores cannot clobber unread bytes.

## Read first

- `crates/evm-fw/asm/arith.S` — in which order does ADD load and store?
- `ThumbAdd.lean` — what does the limb operation prove?
- `AddReference.lean` — how are Rust words related to the arithmetic projection?

## Workflow

1. State the memory and stack layout premises.
2. Prove the result and preservation of unrelated memory.
3. Run `scripts/check-lean-proofs.sh`.

The model starts at named successful-access cutpoints. It does not prove Thumb decoding or the ABI.
