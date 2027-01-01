# Lift RV32 XOR through guest execution

## 1. Where this task sits

Phase 8a — connect extracted register XOR and reconstruction to the guest's instruction path.

## 2. What the developer needs to know

- `crates/mpc-ref/src/rv32.rs` defines R-type field extraction, writeback and the x0 rule.
- `MpcRef/Verification/ShareEncoding.lean` proves reconstruction for the extracted XOR helper.
- `scripts/check-lean-proofs.sh` checks each new result against the existing axiom allowlist.

## 3. The workflow

1. Bridge instruction bits to the extracted R-type fields.
2. Prove that the XOR path opens to the XOR of the source words without consuming triples.
3. Compose decode and register writeback. Keep Sail state refinement and guest-view privacy separate.

## 4. The test cases

| Input | Expected |
| --- | --- |
| Valid XOR with two source registers | Read both source words and reconstruct their XOR. |
| Destination x0 | Discard the write. |
| Any triple pool | XOR leaves it unchanged. |
