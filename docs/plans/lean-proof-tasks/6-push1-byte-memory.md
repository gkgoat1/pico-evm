# Connect PUSH1 helper loops to the Rust stack word

## 1. Where this task sits

Phase 6 Handler equivalence — compose the checked byte-loop bodies along the successful byte-mode PUSH1 path.
The proof starts after the immediate read. It leaves control flow, address formation, and the helper ABI open.

## 2. What the developer needs to know

- `crates/evm-fw/asm/evm.S` — where does PUSH1 write its immediate, and what does `push_word` copy?
- `EvmRef/Verification/ThumbByteLoop.lean` — what aliasing premise does the forward copy require?
- `EvmRef/Verification/ThumbPush.lean` — how does the projected stack word relate to the extracted step?
- Run `scripts/check-lean-proofs.sh` for the build and axiom audit.

## 3. The workflow

1. Compose the clear, final-byte store, and forward copy on the byte-memory model.
2. Prove the destination matches the appended reference word byte for byte.
3. Prove preservation outside the scratch and destination ranges.
4. Run the audit and commit.

## 4. The test cases

| Address | Expected after success |
| --- | --- |
| Destination offsets 0–30 | Zero, regardless of the old scratch contents. |
| Destination offset 31 | The fetched immediate. |
| Outside both ranges | The entry byte is unchanged. |
