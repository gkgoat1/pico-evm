# Bridge the extracted RV32 fetch guard

## Where this task sits

Phase 8a Ideal MPC. Prove the in-bounds aligned fetch consumes the supplied word at PC divided by four, and the EOF guard stops without a fetch.

## Read first

- `crates/mpc-ref/src/rv32.rs` — how do the bounds and instruction budget constrain fetch?
- `MpcRef/Extraction/Funs.lean` — how does Hax represent the loop body?
- `MpcRef/Verification/Rv32Xor.lean` — what does the supplied-word runner already prove?

## Workflow

1. State the result for public, bounded XOR programs.
2. Prove it against the extracted loop without adding an axiom.
3. Run `scripts/check-lean-proofs.sh` and commit.

## Cases

| Input | Expected |
| --- | --- |
| Empty program | Return without fetching or updating the register file. |
| Nonempty program within the cap | Fetch in order and preserve the triple slice. |
| Exactly 10,000 valid words | Complete the final step and exit at the program end. |
