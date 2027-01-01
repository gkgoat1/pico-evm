# Relate PUSH1 stack-slot addressing to the Rust stack

## 1. Where this task sits

Phase 6 Handler equivalence — extend the successful PUSH1 byte-memory proof to all live stack words.
Start after the frame loads and immediate fetch. The instruction stream and helper ABI stay outside the proof.

## 2. What the developer needs to know

- `crates/evm-fw/asm/evm.S` — how does `push_word` compute the destination from the base and height?
- `EvmRef/Verification/ThumbPush.lean` — which two regions change in the composed byte loops?
- `scripts/check-lean-proofs.sh` — where do the public theorem names enter the axiom audit?

## 3. The workflow

1. Prove that `LSLS #5; ADDS` computes the natural slot address when it fits in 32 bits.
2. Define the relation between live stack words and byte memory.
3. Prove successful PUSH1 preserves that relation once the scratch range is disjoint.
4. Run `scripts/check-lean-proofs.sh` and commit.

## 4. The test cases

| Case | Expected |
| --- | --- |
| Empty stack | The new word starts at the stack base. |
| Nonempty stack, scratch outside the live and appended slots | Every old word survives, and the new word starts at `base + height * 32`. |
| Address calculation would wrap | The refinement theorem does not apply. |
