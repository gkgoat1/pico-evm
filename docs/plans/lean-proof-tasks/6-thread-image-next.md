# Use the image relation at NEXT

## 1. Where this task sits

Phase 6 Handler equivalence. Connect a verified jump destination to its handler using the image relation. Runtime pointer writes and AOT image selection remain separate.

## 2. What the developer needs to know

- `ThumbJumpStack.lean` — what does the existing `NEXT` composition need from memory?
- `ThumbDispatch.lean` — which handler-address tag does the tail check?
- Run `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Read the producer and consumer, and identify the proof cutpoint.
2. Prove the relation for the projected model.
3. Add the theorem to the axiom audit and commit.

## 4. The test cases

A valid taken jump dispatches the handler at the destination byte PC.
