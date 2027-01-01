# Dispatch a threaded jump through NEXT

## 1. Where this task sits

Phase 6 Handler equivalence. Carry the routed stream and byte PCs to the existing NEXT tail.

## 2. What the developer needs to know

- ThumbDispatch.lean — which reads and alignment checks does NEXT require?
- Start after `evm_ensure_pc` and the successful bounds check; stream construction is separate.
- Run `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Read the source above and identify the cutpoint.
2. Prove that the frame store preserves the selected stream-word read.
3. Audit the resulting theorem and commit.

## 4. The test cases

NEXT branches to the tagged handler and advances the stream and byte PCs by four and one, respectively.
