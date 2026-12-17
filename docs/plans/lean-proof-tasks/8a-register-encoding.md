# Prove extracted register encoding and XOR reconstruction

## 1. Where this task sits

Phase 8a — per-opcode lifting. Turn the extracted local XOR equation into a reconstruction theorem.

## 2. What the developer needs to know

- `crates/mpc-ref/src/rv32.rs` — each 32-bit share is stored in the last four bytes, big-endian.
- `MpcRef/Verification/RegisterLogic.lean` — the checked low-word decoder and local XOR equation.
- `scripts/check-lean-proofs.sh` — the axiom audit for extracted code.

This slice excludes the guest's instruction decoder and register update, including the x0 rule.

## 3. The workflow

1. Prove the encoder writes the four supplied bytes and zeroes the high bytes.
2. Prove that decoding both shares reconstructs the word.
3. Apply the result to the extracted XOR and run the proof checks.

## 4. The test cases

| Input | Expected |
| --- | --- |
| Word `0x12345678` | Low bytes are `12 34 56 78` and the high bytes are zero. |
| Any register-share pair | Opening the XOR output gives XOR of the opened inputs. |
