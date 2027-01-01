# Simulate local views with authorized output openings

## 1. Where this task sits

Phase 8a — extend the ideal-dealer schedule theorem to each party's local state and final output messages.

## 2. What the developer needs to know

- `ScheduledCircuit.lean` reconstructs the clear result and couples incoming gate views.
- `IdealDealer.lean` gives the local Beaver update as a function of those views.
- `scripts/check-lean-proofs.sh` audits the new simulation theorem.

The schedule and output register list are public. There is no guest branching, memory access, or transport in this task.

## 3. The workflow

1. Replay each party's sent masks and final local registers from its initial shares and incoming views.
2. Compute peer output shares from the replayed local shares and authorized clear outputs.
3. Prove that uniform views simulate the replay and output messages exactly under ideal triples.

## 4. The test cases

| Case | Expected |
| --- | --- |
| XOR-only schedule | Local replay needs no dealer samples. |
| Later gate reads an overwritten register | Local replay uses the updated share. |
| Only selected final registers open | The simulator needs clear values only at those registers. |
