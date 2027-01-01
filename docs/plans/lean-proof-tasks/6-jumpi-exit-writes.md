# Carry all projected JUMPI writes into DONE

## 1. Where this task sits

Phase 6 Handler equivalence — compose the height and target writes with the existing continuation and halt rules. Resolved literals and the helper ABI remain outside this proof.

## 2. What the developer needs to know

- `ThumbJumpStack.lean` — `byteJumpiStackWrites_eq` identifies the writes and preserves the branch decision.
- `ThumbMemory.lean` — an aligned word read depends only on its four bytes.
- `ThumbReturn.lean` — `DONE` and the halt tail use the saved stack and literal words.

## 3. The workflow

1. Show that the composed body preserves word reads outside its write regions.
2. Use those reads in the continuation and error-return proofs.
3. Audit the theorems with `scripts/check-lean-proofs.sh`.

## 4. The test cases

| Body result | Expected under the separation premises |
| --- | --- |
| Success | Continue at the original tagged continuation with the computed bytecode PC. |
| Error | Preserve the body writes and add the four-byte halt status store. |
