# Verify the two Thumb operand copies

## 1. Where this task sits

Phase 6 Handler equivalence — establish the scratch operand relation used by the byte-mode JUMPI decision.
The proof starts after frame loads. It covers the projected `pop2` memory effects, not helper calls or ABI.

## 2. What the developer needs to know

- `crates/evm-fw/asm/evm.S` — which word reaches each scratch slot, and when does `pop2` stop?
- `EvmRef/Verification/ThumbPush.lean` — how is the live stack represented in byte memory?
- `EvmRef/Verification/ThumbByteLoop.lean` — what separation does the copy proof require?

## 3. The workflow

1. Model the height decrement, slot arithmetic and copy for each successful pop.
2. Prove that the copies preserve the remaining stack and populate scratch in top-first order.
3. Check that empty and singleton stacks both return underflow.
4. Pin the assembler slices and run `scripts/check-lean-proofs.sh`.

## 4. The test cases

| Entry stack | Expected |
| --- | --- |
| At least two words | Scratch holds the top word, then the second word. Height decreases by two. |
| Empty | Return status 3 without writing scratch. |
| Singleton | Copy the only word and return status 3 after the second pop fails. |
