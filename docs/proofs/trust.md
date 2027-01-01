# Trust base

What the Lean proofs in this repository establish, and exactly what remains
assumed. Every entry is either a pinned dependency, a documented axiom, or a
deliberate scope boundary. Nothing here is aspirational: statements marked
"proved" are audited by `scripts/check-lean-proofs.sh`.

This document exists because a proof is only as strong as its assumptions, and
the assumptions must be readable without reading the proof scripts.

---

## 1. Toolchain and dependencies

| Item | Pin |
| --- | --- |
| Rust | `1.100.1`, target `thumbv6m-none-eabi` (`rust-toolchain.toml`) |
| Lean | `leanprover/lean4:v4.35.0` (both packages) |
| Hax | `cryspen/hax-lean` `v0.3.41` |
| Aeneas | `pereq-dev/aeneas` `build-2b9e3ea` |
| EVM model | `evmts/guillotine-mini` `c2fed4b3061f6626e73ac26eeedcaf2fba8b286f`, subdir `spec/lean` |

Both Lake packages (`crates/evm-ref/proofs/lean/evm-ref`,
`crates/mpc-ref/proofs/lean/mpc-ref`) build clean. There are **no `sorry`s** in
either tree.

## 2. Axiom footprint

Every listed theorem is audited by `scripts/check-lean-proofs.sh`, which runs
`Lean.collectAxioms` and rejects anything outside:

```text
propext, Quot.sound, Classical.choice
```

244 `PicoEvm.*` and 41 `MpcRef.*` theorems are gated. A new axiom introduced by a
proof fails the gate rather than passing silently.

### Declared axioms

The only `axiom` declarations are `CoreFmtDebug.fmt` instances in
`Assumptions/FunsExternal.lean` for both packages (18 total, e.g.
`Status.Insts.CoreFmtDebug.fmt`, `floram.Floram.Insts.CoreFmtDebug.fmt`). These
exist because Hax extraction drops formatting implementations. They are
**display-only** and appear in no correctness statement.

## 3. Assumed, not proved

### 3.1 The EVM specification model

`evm-lean-spec` (guillotine-mini) is taken as the EVM semantics. The agreement
theorems are stated *against* it: `PicoEvm.Guillotine.*` proves the extracted
reference matches this model where they overlap. If the model is wrong about
EVM, the theorems are wrong with it. Mitigation is external: guillotine-mini
ships its own conformance suite.

### 3.2 The Thumb semantics

`EvmRef/Verification/*.lean` models the ARMv6-M fragment the firmware uses
(mnemonic level, project-owned). It is **not** derived from a verified ISA
model, and nothing differentially compares it against a real ARM implementation:
`scripts/qemu.sh` runs the *firmware* under QEMU against hardcoded expectations
(`expect_word`/`expect_status`), and `evm-fw` has no dependency on the Lean
models. So the suite catches firmware regressions, not errors in the mnemonic
semantics.

The only check tying the models to the source is
`scripts/check-thumb-stop.sh`, which anchors modelled instruction sequences to
the assembler text verbatim — a drift check. Neither establishes that the
mnemonic semantics match DDI0432C, and the Fox HOL4 M0 oracle comparison listed
in the plan has not been built. Treating the Thumb fragment as correct is
therefore an **unmitigated assumption**, the largest one in this trust base.

### 3.3 The assembler and linker

GAS encodings, literal pools, and `symbol+1` Thumb tagging are assumed.
`check-thumb-stop.sh` checks that specific blocks in `evm.S`/`arith.S` match the
strings the models were written from — a drift check, not an encoding proof.

### 3.3a Hax regeneration

Both `hax.toml` scenarios set `project-files = false`, so a `cargo hax` run does
not regenerate `lakefile.toml`/`lake-manifest.json`. This keeps the pinned
`aeneas` and `hax` revisions above. Per hax-types' `LeanOptions` documentation,
that key disables generation of the Lean package files; without it the pins are
silently lost on the next extraction. `mpc-ref` lacked the key until commit
`ad34552`.

### 3.4 Host callbacks

Keccak, Merkle/storage, precompiles, and ChaCha are outside the proof boundary.
Their behaviour enters only through modelled host tables; the models assume the
table entries are what the host implements. F1600 agreement likewise takes the
host's 200-byte result as an explicit hypothesis: it proves the surrounding
opcode semantics, not the host permutation implementation. Executable
permutation vectors are gated separately.

### 3.5 The TripleGen idealization (Phase 8b cut)

MPC proofs assume uniform, correctly shared Beaver triples are available. The OT
interface is the permanent idealization cut: the OT-extension refill reduction
and any reduction to base OTs are **not** implemented. Deferred by decision.

---

## 4. Proved

Highlights, all axiom-gated. See `docs/plans/lean-proof-tasks/checkpoint.md` for
the full running record.

### EVM reference (`crates/evm-ref`)

- Arithmetic: ADD and MUL word operations agree with the extracted Rust
  (`wrapping_add`/`wrapping_mul`), including the full 64-byte projected MUL
  product and the low-32-byte big-endian result.
- Stack/model bridge: `add_agreement`, `add_underflow_agreement`,
  `mul_agreement`, `mul_underflow_agreement`, `push1_agreement`,
  `jumpi_agreement`, `stop_agreement`, `invalid_agreement`.
- Thumb handler projections for PUSH1, ADD, MUL, JUMPI, STOP, JUMPDEST, plus the
  shared `evm_binop` wrapper: entry save, operand addressing, and status routing.
- End-to-end handler composition: `ThumbAddHandler.success_to_continuation` and
  `ThumbMulHandler.success_to_continuation` connect each ordered body proof to
  its exit and to `evm_ref.step` in a single statement.
- Shared `push_word` helper contract (`ThumbPushWord`), including that the
  ordered form used by ADD/MUL is that same helper.
- Consistency of the two independent `evm_binop` tail projections
  (`ThumbAddExit.tail` vs `ThumbBinop.route`) on branch selection and `pc`.
- F1600: checked layout/gas arithmetic, memory growth and writeback, plus
  memory-aware model/reference agreement for success, underflow, and out-of-gas
  in the resident window. `ThumbF1600` proves the core pop/fit/offset/expansion/
  host-writeback/status/`DONE` projection and its reference stack/memory
  agreement, joined monolithically by
  `ThumbF1600HandlerAgreement.f1600_handler_agreement` with frame fields, host
  table entries, and the host callback contract as explicit premises. Host
  permutation correctness beyond vectors remains open; see
  `docs/plans/lean-proof-tasks/9-f1600-agreement.md`.

### MPC reference (`crates/mpc-ref`)

- Beaver gate algebra and opening (`Algebra.beaver_open`).
- Ideal masks and adaptive coupling (`IdealMasks.*`).
- RV32 register logic and comparison (`RegisterLogic.*`, `Rv32Compare.*`).
- Bitwise circuit correctness (`BitwiseCircuit.Expr.shared_correct`).
- AND/XOR instruction steps, triple-slice suffix discipline, public fast paths,
  and the private-path view/replay/sampling chain for Phase 8a.

## 5. Known divergence boundaries

These are scope limits, documented rather than silently assumed away. Each means
an agreement theorem holds only where all parties agree.

| Boundary | Firmware | Model | Rust reference |
| --- | --- | --- | --- |
| Gas | not metered | charged per opcode | not tracked |
| Stack cap | 128 words, status 4 | 1024 (`stackLimit`) | no cap |

Consequences: `mul_out_of_gas` and `push1_overflow_agreement` record the
asymmetry explicitly. For stack sizes 128..1023 the firmware rejects while model
and reference execute; at 1024+ the model rejects while the reference appends.

## 6. Not modelled

- Register effects of `blx`/`bx` transfers.
- Instruction-level decoding of handler bodies (the fragment semantics assumes
  decoded mnemonics).
- The AOT threaded-image producer in `machine.rs` (the runtime consumer proofs
  assume a populated image relation).
- Transport privacy, memory traffic, and secret control flow in the MPC setting.
- Paged `NEXT` and full firmware simulation.

## 7. How to verify

```sh
scripts/check-lean-proofs.sh   # builds both packages, checks source drift, audits axioms
scripts/qemu.sh                # firmware suite (QEMU)
cargo test                     # host tests
```

`scripts/check-sail-rv32.sh` checks a Sail-generated RV32 Lean directory and
requires that directory as its argument; it is not runnable standalone and is
not part of the default gate above.

A trust-base change (new axiom, new assumption, new divergence boundary) should
land with the proof that needs it, in the same commit.
