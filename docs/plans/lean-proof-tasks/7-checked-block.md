# Compose checked bytecode steps

## 1. Where this task sits

Phase 7 — loop composition. Reuse the checked PUSH1, ADD and JUMPDEST steps in the two bounded bytecode runners.

## 2. What the developer needs to know

- `EvmRef/Verification/Guillotine.lean` — the frame relation and successful opcode agreements.
- `EvmRef/Verification/StopRefinement.lean` — one successful step advances the extracted runner's fuel iterator.
- `scripts/check-lean-proofs.sh` — builds the packages and audits the composition theorem.

**Boundary:** An explicit STOP ends the trace. This does not prove bytecode front-end acceptance or firmware execution.

## 3. The workflow

1. Index a checked trace by its initial states, final states and number of steps.
2. Build trace steps from the existing PUSH1, ADD and JUMPDEST theorems.
3. Induct on the trace to show that both runners reach the indicated result.

## 4. The test cases

| Input | Expected |
| --- | --- |
| STOP with a fuel tick | The runners halt without advancing the bytecode PC. |
| Successful PUSH1, ADD or JUMPDEST before a checked suffix | Consume one tick and compose with that suffix. |
