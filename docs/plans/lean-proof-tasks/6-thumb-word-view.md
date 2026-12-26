# Connect Thumb byte and word memory

## 1. Where this task sits

Phase 6 Handler equivalence — give the byte-loop and `DONE` models a common memory view.
The caller still supplies alignment and readable/writable regions.

## 2. What the developer needs to know

- `ThumbByteLoop.lean` — byte writes and preservation outside copied regions.
- `ThumbReturn.lean` — optional aligned word reads and the status store.
- `ThumbJumpStack.lean` — the operand-copy and return seam.

## 3. The workflow

1. Define the little-endian word view of byte memory.
2. Prove disjoint byte changes preserve word reads.
3. Relate an aligned four-byte store to the existing word update.
4. Run `scripts/check-lean-proofs.sh` and commit.

## 4. The test cases

| Case | Expected |
| --- | --- |
| Bytes `78 56 34 12` at an aligned address | Read `0x12345678`. |
| Byte changes outside a read's four bytes | Preserve the read. |
| Store at a writable aligned address | Update that word and preserve other aligned words. |
