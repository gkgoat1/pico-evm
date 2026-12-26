# Verify the Thumb DONE tail

## 1. Where this task sits

Phase 6 Handler equivalence — model the shared tail that consumes the handler's eight-byte save area.
Start after the handler body. Literal resolution and saved-frame layout are inputs.

## 2. What the developer needs to know

- `crates/evm-fw/asm/evm.S` — how does `DONE` choose a target from r0?
- `EvmRef/Verification/ThumbReturn.lean` — what does `evm_halt` assume at entry?
- `EvmRef/Verification/ThumbPush.lean` — which outcome supplies status 2 on truncated PUSH1?
- Run `scripts/check-lean-proofs.sh` for source drift, builds, and the axiom audit.

## 3. The workflow

1. Model stack unwinding, the two literal reads, and the tagged branch.
2. Prove success reaches the continuation and errors reach `evm_halt`.
3. Compose truncated PUSH1 with `DONE` and the existing interpreter epilogue.

## 4. The test cases

| Handler result | Expected |
| --- | --- |
| Zero and a tagged continuation | Resume at the continuation with the handler save area popped. |
| Status 2 and a tagged halt address | Return status 2 through the interpreter epilogue. |
| Untagged branch target | The projected tail rejects it. |
