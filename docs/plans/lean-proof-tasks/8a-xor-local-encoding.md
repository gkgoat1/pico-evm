# Relate register XOR to each party’s encoded output

## 1. Where this task sits

Phase 8a Ideal MPC. Prove the extracted helper emits the canonical encoding of each lane’s XOR.

## 2. What the developer needs to know

- `ShareEncoding.lean` — what bytes does the constructor write?
- The proof covers register XOR only, not memory traffic, transport, or secret control flow.
- Run `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Identify the existing extracted operation and its projection.
2. Prove the exact local outcome.
3. Add the result to the axiom audit and commit.

## 4. The test cases

Both lanes encode their own XOR with zero high bytes.
