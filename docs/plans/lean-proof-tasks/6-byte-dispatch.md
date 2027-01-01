# Prove the byte-mode dispatch tail

## 1. Where this task sits

Phase 6 — connect opcode selection to the handler entry. Start after byte fetch and the optional trace callback.

## 2. What the developer needs to know

- `evm.S` at the final `1:` in `evm_loop` — saves the bytecode PC and indexes the table.
- `ThumbStop.lean` — Thumb branch semantics and terminal handlers.
- `StopRefinement.lean` — ABI and reference cutpoints.

**Settled:** Model the mnemonic tail. Require explicit memory and resolved literal premises.

**Run:** `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Restate the inputs at the dispatch tail.
2. Model the status-independent dispatch and prove its state updates.
3. Check the symbolic instruction sequence and known table entries against the source.
4. Audit the theorem and record what still depends on fetch and threaded dispatch.

## 4. The test cases

| Input | Expected |
| --- | --- |
| Opcode `0x5b` and its tagged handler | Branch to the selected handler and advance the bytecode PC. |
| A dispatch entry with a clear Thumb tag | Reject the transfer in the model. |
