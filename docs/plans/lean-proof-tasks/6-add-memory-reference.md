# Relate ADD memory to the Rust result

## Where this task sits

Phase 6 Thumb handler equivalence. Use the extracted Rust ADD loop to identify the 32 destination bytes, including exact aliasing with either operand.

## Read first

- `crates/evm-fw/asm/arith.S` — in which order does ADD load and store?
- `ThumbAdd.lean` — what does the limb operation prove?
- `AddReference.lean` — how are Rust words related to the arithmetic projection?

## Workflow

1. State the memory and stack layout premises.
2. Prove the result and preservation of unrelated memory.
3. Run `scripts/check-lean-proofs.sh`.

The model starts at named successful-access cutpoints. It does not prove Thumb decoding or the ABI.
