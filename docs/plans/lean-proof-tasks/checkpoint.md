# Proof checkpoint — 2026-12-16

Window: 2026-12-13 to 2026-12-16. Baseline: the first proof checkpoint at `0a7a17e`.

## 1. Headline

**Selected instruction and protocol proofs now compose. Neither interpreter has an end-to-end proof.**

| Phase | Checked result | Evidence |
| --- | --- | --- |
| 0–2: Toolchains and extraction | Rust 1.100.1 and both Lean packages build | `rust-toolchain.toml`, `hax.toml` |
| 3: EVM model | STOP, INVALID, EOF, JUMPDEST, successful ADD, and both PUSH1 boundary outcomes | `Guillotine.lean` |
| 4: RV32 model | Sail I/M export builds; signed comparison and XOR bridges pass the standard axiom audit | `SailCompare.lean`, `SailXor.lean` |
| 5–6: Thumb and handlers | Byte STOP and EOF returns; threaded NEXT through JUMPDEST; ADD arithmetic | `StopRefinement.lean`, `ThumbDispatch.lean`, `AddReference.lean` |
| 7: Loop composition | Both bytecode runners follow certified paths with PUSH1, ADD and JUMPDEST through STOP | `Guillotine.CheckedBlock.runs` |
| 8a: Ideal MPC | Extracted RV32 XOR step; correctness and pre-output view simulation for public bitwise schedules | `Rv32Xor.lean`, `IdealDealer.lean`, `ScheduledCircuit.lean` |

## 2. What it means

`scripts/check-lean-proofs.sh` builds both packages, checks assembly source drift, and audits listed theorems.
Its allowlist is `propext`, `Quot.sound`, and `Classical.choice`.
The separate `scripts/check-sail-rv32.sh` checks the generated Sail fragment and its two bridges.
The XOR clause no longer pulls in axioms from floating-point execution.

The Thumb results start at named cutpoints, with resolved literals and memory layout supplied as premises.
The source checker and a STOP disassembly spot check do not establish decoder or CPU correctness.
The ideal MPC simulator covers triple shares and opening messages, plus local computation from those observations.

## 3. Still open

- **EVM:** remaining opcodes and error cases, host callbacks, sentinel and resume semantics, and full firmware simulation.
  The ADD arithmetic theorem does not establish the Thumb loads, stores, aliasing, or ABI.
- **Thumb validation:** full mnemonic coverage and the QEMU, Fox HOL4, and DDI0419 validation matrix remain open.
- **RV32:** the I/M export reuses upstream RV32 platform parameters. A standalone hart configuration, decoder,
  register file, and PC refinement are open.
- **Ideal MPC:** public branch operands, addresses, and authorized openings still need an explicit leakage policy.
  The Rust reference holds both shares. Fixed scans do not establish ORAM privacy, and the test mixer is not a PRG.
- **OT refill:** deferred as agreed. Neither the dealer model nor the circuit proof implements the refill reduction.
