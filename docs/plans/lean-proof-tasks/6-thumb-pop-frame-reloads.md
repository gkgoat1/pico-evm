# Check the repeated frame loads in Thumb `pop2`

## 1. Where this task sits

Phase 6 Handler equivalence — relate frame-backed `pop_word` and `pop2` to the height-store model. Start after the helper prologues; access permissions and the ABI remain premises.

## 2. What the developer needs to know

- `crates/evm-fw/asm/evm.S` — `pop_word` loads the base after writing the height; `pop2` reloads scratch before the second pop.
- `ThumbPop.lean` — the current model carries frame fields as values across both pops.
- `ThumbMemory.lean` — the word view explains when a store or disjoint byte copy preserves a read.

## 3. The workflow

1. Model the frame loads in order, with missing reads represented by `none`.
2. Prove that a nonempty pop uses the original base after its height store.
3. Carry the base and scratch fields across the first copy and read the new height for the second pop.
4. Audit the results with `scripts/check-lean-proofs.sh`.

## 4. The test cases

| Entry state | Expected |
| --- | --- |
| Height zero | Underflow without reading the stack base. |
| Height one | First pop stores zero; second pop reads zero and underflows. |
| Two operands | Reload the same scratch pointer and base, and use the decremented height. |
