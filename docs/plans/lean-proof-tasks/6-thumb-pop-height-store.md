# Check the frame-height stores in Thumb `pop2`

## 1. Where this task sits

Phase 6 Handler equivalence — connect the projected height to the bytes at `frame+36`. Start after frame loads. This does not model reloading frame pointers or the helper ABI.

## 2. What the developer needs to know

- `crates/evm-fw/asm/evm.S` — `pop_word` writes the decremented height before copying its operand.
- `ThumbPop.lean` — the projected pop calculates the new height but currently omits the store.
- `ThumbMemory.lean` — an aligned store updates the corresponding little-endian word.

## 3. The workflow

1. Prove that an aligned word store commutes with a copy when it touches neither range.
2. Insert the store before each successful copy and prove the final height and memory relation.
3. Audit the result with `scripts/check-lean-proofs.sh`.

## 4. The test cases

| Stack | Expected |
| --- | --- |
| Empty | No height store or scratch copy. |
| Singleton | Store zero and copy the top word; the second pop fails. |
| Two or more words | Store the decremented height before each copy. The final height is two lower. |
