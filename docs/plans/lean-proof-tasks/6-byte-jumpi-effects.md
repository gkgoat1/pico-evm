# Compose the byte-mode JUMPI decision

## 1. Where this task sits

Phase 6 Handler equivalence — start after two successful pops and a byte-mode dispatch.
Compose the checked condition scan, target decoder, and lookup in an initialized bitmap.

## 2. What the developer needs to know

- `crates/evm-fw/asm/evm.S` — which path calls `evm_take_jump`, and what does it write to `r7`?
- `EvmRef/Verification/ThumbJump.lean` — what do the three helper models return?
- `EvmRef/Verification/JumpScan.lean` — what relates an initialized bitmap to the Rust check?

## 3. The workflow

1. Model status and `r7` at the end of the byte-mode branch decision.
2. Relate the decision to the extracted Rust step, keeping the two status vocabularies distinct.
3. Pin the assembly slices and run `scripts/check-lean-proofs.sh`.

## 4. The test cases

| Branch | Expected |
| --- | --- |
| Zero condition | Use the post-dispatch PC without validating the target. |
| Nonzero condition, valid target | Set the PC to the decoded target. |
| Nonzero condition, invalid target | Firmware returns status 6; Rust reports Invalid and retains the opcode PC. |
