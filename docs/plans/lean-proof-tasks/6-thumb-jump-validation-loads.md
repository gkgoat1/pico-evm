# Check frame reloads in byte-mode jump validation

## 1. Where this task sits

Phase 6 Handler equivalence — connect `evm_is_dest` and the byte-mode `evm_take_jump` path to the aligned word view. The jump-map check and helper ABI remain separate.

## 2. What the developer needs to know

- `crates/evm-fw/asm/evm.S` — length is read before the bounds check, and the bitmap pointer only on the in-bounds path.
- `ThumbJump.lean` — `byteJumpiSaveTarget` checks a resolved bitmap and reloads a saved target on success.
- `ThumbMemory.lean` — an aligned word store preserves other aligned reads.

## 3. The workflow

1. Model the ordered validation reads and the scratch reload in byte mode.
2. Prove that disjoint frame fields let these reads refine the resolved-input model.
3. Audit the rules with `scripts/check-lean-proofs.sh`.

## 4. The test cases

| Case | Expected |
| --- | --- |
| Target out of bounds | Return status 6 without reading the bitmap pointer. |
| Fitting, in-bounds target | Use the bitmap pointer read after the target store. |
| Valid target | Reload the scratch pointer and recover the saved PC. |
