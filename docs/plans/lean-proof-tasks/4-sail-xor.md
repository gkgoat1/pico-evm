# Bridge RV32 XOR to Sail's execution clause

## 1. Where this task sits

Phase 4 — connect the extracted XOR instruction proof to the generated Sail model.

## 2. What the developer needs to know

- `MpcRef/Verification/Rv32Xor.lean` proves the extracted instruction step.
- Generated `LeanRV32IM/MextInsts.lean` defines Sail's R-type execution clause.
- `scripts/check-sail-rv32.sh` builds the required generated modules and audits the bridge.

The bridge assumes the Sail source reads return the reconstructed Rust operands. It does not establish the
register-file relation, link the instruction decoders, or model Sail's enclosing fetch and PC update.

## 3. The workflow

1. Specialize the generated clause to XOR, preserving the order of register reads.
2. Substitute the reconstructed operands at that read boundary.
3. Prove Sail writes the opened Rust result and retires successfully. Audit the theorem.

## 4. The test cases

| Given | Expected |
| --- | --- |
| Sail reads matching the two opened source words | Its XOR clause writes the opened Rust result. |
| Legal extracted XOR word and any triple slice | The extracted step returns the entire slice unchanged. |
