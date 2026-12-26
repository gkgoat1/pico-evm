# Check the Thumb jump-map selection

## 1. Where this task sits

Phase 6 Handler equivalence — check the suffix of `evm_take_jump` after validation and target reload. Map construction and the caller’s helper stack remain outside the proof.

## 2. What the developer needs to know

- `crates/evm-fw/asm/evm.S` — a null map keeps the byte PC in r7; a nonzero map indexes a word table.
- `ThumbMemory.lean` — aligned reads use the word view; the threaded PC store uses the byte store.
- `scripts/check-lean-proofs.sh` — audits the resulting theorem names.

## 3. The workflow

1. Model the resolved map-pointer read, table lookup, and conditional frame store.
2. Prove the byte and threaded outcomes, including a zero table entry.
3. Run the proof audit and commit.

## 4. The test cases

| Map state | Expected |
| --- | --- |
| Null pointer | Select the byte target with no memory write. |
| Nonzero pointer, zero entry | Report status 6 and keep r7. |
| Nonzero pointer, nonzero entry | Select the stream address and save the byte target in the frame. |
