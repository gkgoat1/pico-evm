# Plan: Lean-based proof stack for pico-evm — Rust upgrade, ISA models, interpreter and MPC equivalence

Status: draft for review. Where this plan disagrees with `docs/plans/state-machine-and-mpc.md`, that file still wins until this one is accepted. This plan extends `docs/sketches/formal-models.md` with the model choices research found in December 2026, and turns the sketch's optional milestones into a sequenced program.

---

## 0. Executive summary

Three workstreams, ordered so each leaves a checkable artifact and nothing gates on anything unstarted:

1. **Rust upgrade.** `rust-toolchain.toml` is pinned at 1.85.0; latest stable is **1.100.1** (2026-11-27). The constraint documented in this repo — Solar's MSRV tracks current stable and is built with an explicit newer toolchain *without* moving the pin — changes here: the pin moves to 1.100.1 and the separate Solar toolchain goes away.
2. **ISA models + assembly equivalence.** Find or build Lean models for EVM bytecode, RISC-V (RV32IM guest), and Thumb-1. Extract the Rust reference implementations (`evm-ref`, `mpc-ref`) with Hax (0.4/0.5, Charon+Aeneas backend, `cargo hax into lean`), and prove each assembly component equivalent to the extracted reference. Thumb is the hard one: no public Lean model of ARMv6-M exists; the plan is a project-owned fragment semantics for the ~30 instructions the firmware uses, or a port of Fox's HOL4 M0 model as an oracle. EVM and RISC-V both have strong public Lean models to adopt.
3. **Interpreter and MPC proofs.** Prove (a) each interpreter (the Thumb EVM interpreter, the RV32IM MPC guest) equivalent to its model, and (b) the MPC layer correct — completeness and privacy — **first under an ideal-triples assumption**: assume uniform, correct Beaver triples are available, and prove the two-party shared machine executes RISC-V programs with correctness and the necessary privacy notions. The OT-extension triple-refill reduction is a second, independent phase with a longer timeline. The protocol is the two-party XOR-share setup described in `state-machine-and-mpc.md` §3–4 (Beaver triples over GF(2^256), Floram/Duoram sharing, semi-honest).

Overall risk profile: item 1 is a day of work. Item 2's EVM and RISC-V halves are adoption + simulation proofs (weeks); the Thumb half is the genuinely open research step (months). Item 3b's MPC proof in Lean has precedent only in EasyCrypt; a Lean formalization of the semi-honest 2PC algebra is new ground and should be scoped as a separate, possibly contract-funded effort.

---

## 1. Workstream 1 — Upgrade to latest stable Rust

### 1.1 Current state

Superseded: the upgrade is done (see decision 5 and the commit history). Kept for the record — `rust-toolchain.toml` was pinned at 1.85.0, and the `+stable` Solar workaround in `docs/plans/state-machine-and-mpc.md` §6 was removed as part of the upgrade. The compat items below remain the checklist the upgrade was executed against.

- `rust-toolchain.toml`: `channel = "1.85.0"`, `targets = ["thumbv6m-none-eabi"]`.
- Host default: stable (currently tracks 1.100.x).
- `docs/plans/state-machine-and-mpc.md` §6: Solar (`=0.3.1`, `codegen` feature) is built with an explicit newer toolchain via `cargo +stable test -p evm-build --features solar`; the doc explicitly says **do not** move `rust-toolchain.toml` off 1.85 to satisfy Solar.
- risc0 toolchain installed separately (per `~/.agents/docs/risc0-rust-setup.md`) — untouched by this work.

### 1.2 Target

`channel = "1.100.1"` (latest stable; 1.100.0 released 2026-11-12, 1.100.1 point release 2026-11-27). Keep `targets = ["thumbv6m-none-eabi"]`.

### 1.3 Known compatibility items to check

| Item | Risk | Mitigation |
| --- | --- | --- |
| Never type fallback change to `!` on all editions (1.100.0) | Low–medium. Can affect code that ignores results of generic functions; may surface more unreachable-code detection | Build and fix; `cargo fix` handles most; watch for `Infallible`-related inference changes |
| Closure capture precision in `if let` (1.100.0 compat note) | Low | New errors are local fixes |
| `asm!` high-register validation on `thumbv6m-none-eabi` (strict since 1.65; not new) | None if the tree already builds on 1.85 | Existing firmware asm in `evm.S`/`arith.S` is raw `.S` files, not `asm!` — unaffected |
| Workspace member crates (`bn254`, `evm-rt` on firmware pin; the rest host-only) | Low | Whole workspace builds in one pass once the pin moves |
| Solar 0.3.1 | **Removed constraint.** Solar MSRV tracks current stable; with the workspace at 1.100.x the `solar` feature builds without a second toolchain. Simplify the build doc: `cargo test -p evm-build --features solar` with no `+stable` | Re-check Solar version pin; consider bumping `=0.3.1` to the current release while touching it |
| Dependency drift in `Cargo.lock` (embedded crates: `cortex-m`, `embedded-hal`, `chacha20poly1305`, etc.) | Low–medium | `cargo update` incrementally; run the QEMU suite (`sload-pending`, `sload-pending-call`, opcode + Solidity suites) after each bump |

### 1.4 Steps

1. Bump `rust-toolchain.toml` to 1.100.1; `rustup toolchain install`.
2. `cargo build` for default members (host + firmware), then `cargo build --target thumbv6m-none-eabi` for `evm-fw`.
3. `cargo update` in small increments; run the full QEMU suite and host tests per increment.
4. Remove the `+stable` toolchain workaround for Solar from `docs/plans/state-machine-and-mpc.md` §6 and the README build section; decide the Solar version bump separately (announce before changing, per global versioning policy).
5. Tag the repo at the last-known-good 1.85 state before starting (`[AI]` commit style) so `git bisect` can find any regressed dependency bump.

**Deliverable:** green workspace on 1.100.1, QEMU suite `ok`, one commit series, doc updates.

---

## 2. Workstream 2 — ISA models and assembly equivalence via Hax

### 2.1 The three components and their references

| Component | Assembly/binary | Rust reference to extract | Public Lean model? |
| --- | --- | --- | --- |
| EVM interpreter | `crates/evm-fw/asm/evm.S` (2.7k lines, Thumb-1) | `crates/evm-ref` (pointer-free opcode step) + new baseline per `formal-models.md` §3 | **Yes — several.** Pick one below |
| MPC guest | RV32IM program run under MPC (committed via `evm-build` pin library) | `crates/mpc-ref/src/rv32.rs` | **Yes** — Sail RISC-V → Lean |
| `arith.S` word ops | `evm_u256_add/mul/divmod/addmod/mulmod/exp`, memcpy, bzero | Same Rust functions as the EVM baseline | N/A — part of the EVM simulation, not a separate ISA |

Plus the MPC algebra itself (`mpc-ref` XOR shares, GF(2^256) carryless multiply, Floram DPF) — that is workstream 3, not an ISA.

### 2.2 Model selection (the research answer)

**EVM — recommended: adopt an existing Lean model as the *specification*, keep `evm-ref` as the *implementation-side reference*.**

Candidates found (all Lean 4, all current):

| Model | Shape | Fit |
| --- | --- | --- |
| **evmts/guillotine-mini `spec/lean`** | Executable small-step, per-fork (Cancun–Prague), Std-only, **210 kernel-checked theorems incl. rollback/journal, EIP-150, STATICCALL, ETH conservation**; used as differential-fuzzer reference | Best fit: covers the call tree, journal/revert, static semantics — exactly the pieces `evm.S` implements. Its `Machine`/`MultiFrame` modules map onto the frame + host-call structure of the assembly |
| powdr-labs/evm-semantics | Prop-valued relational small-step + executable shadow `stepF`, EEST conformance clean, used by their verified Yul compiler | Strong second. Relational form is nice for simulation proofs; less theorem infrastructure around calls/journal |
| Philogy/LeanEVM | Yield/resume frame machine (Signal-based), YP Θ/Λ/Υ entry points | Attractive conceptually (its frame/suspend structure resembles the `ST_PENDING` yield design), WIP, less conformance evidence |
| NethermindEth/EVMYulLean | Original; older Lean | Superseded by the forks above |
| Formal Land's revm specification | Rust→Rocq (rocq-of-rust), 94% instruction equivalence | Wrong prover, and it specifies revm not the EVM per se. Useful as prior art for the proof shape of "Rust EVM ≡ spec" |

**Decision to make (comment needed):** adopt guillotine-mini's spec as the EVM ground truth for the subset this firmware implements (no gas — the firmware replaces gas with caps, so the adopted model must be used with its gas layer factored out; the caps map to the model's limits, not to Appendix G). Pin it as a Lake dependency at a commit, write a `picoevm` fork configuration (caps instead of gas, host-callback semantics as opaque functions), and state the equivalence theorem against *that* pinned commit. powdr's model is the fallback if guillotine-mini's structure fights the simulation.

**RISC-V — recommended: Sail RISC-V → Lean (opencompl), the model already anticipated in `formal-models.md` §1.**

- `opencompl/sail-riscv-lean-executable`: full official Sail RISC-V spec translated to Lean (Lindy Labs + Cambridge + Galois, EF-funded). WIP backend; not executable/polished.
- `opencompl/riscv-lean`: hand-polished RV64 bitblastable semantics **proved equivalent** to the Sail-generated one. RV64I+M+B extensions; **no RV32 target listed** — this is the main gap, since `mpc-ref`'s guest is RV32IM.
- `riscv/sail-riscv` upstream now ships a `lean_emulator` target itself, so the Lean export path is becoming first-party.

**Decision to make:** either (a) use `sail-riscv-lean-executable` configured for RV32 (the Sail model supports RV32I/RV32E; the Lean export generation is configurable per module set), accepting rough generated code, or (b) prove `mpc-ref/src/rv32.rs` against a *hand-written* Lean RV32IM semantics and check it differentially against the Sail emulator + QEMU. Recommend (a) with (b)'s differential tests as validation, mirroring the NoCompiler audit methodology. The guest is committed code with a known instruction list, so the needed fragment is small.

**Thumb — no public Lean model exists. This is the gap `formal-models.md` §1 already identified; nothing found changes that conclusion, but three new pieces help:**

1. **Fox's HOL4 M0 model** (`HOL examples/l3-machine-code/m0`) remains the only public model of exactly ARMv6-M. Chip-tested (Campbell & Stark). HOL4, not Lean.
2. **h5i-dev/NoCompiler** has a Lean ARMv7E-M/Thumb-2 model (Cortex-M4/M7), independently audited against DDI0403E, `llvm-mc`, and 1,041 QEMU differential tests — the audit *methodology* is directly reusable. Its instruction semantics are tested-not-proved, and ARMv7-M ⊃ ARMv6-M (v6-M is v7-M's 16-bit encodings minus CBZ/CBNZ/IT, plus BL/DMB/DSB/ISB/MRS/MSR), but reusing it means auditing the superset and proving the v6-M restrictions.
3. **Sail's Lean backend** exists (used at scale on RISC-V; xv6iris) but there is **no ARMv6-M Sail model** — the A-profile sail-arm packages don't cover M-profile, and the Hannover thesis that wrote one is unpublished.

**Recommended path (Thumb):** write a project-owned Lean semantics of the **mnemonic fragment** `formal-models.md` §3 lists (~30 instruction forms across loads/stores/moves/arith/shifts/branches/calls, plus `.ltorg` literal pools, `.word` dispatch tables, and the `symbol+1` Thumb bit), and validate it three ways:
- differential step-level testing against QEMU (`-cpu cortex-m3`, acknowledging the M3-model caveat already in the README),
- spot checks against Fox's `NextStateM0` (run the HOL4 model as an external oracle — no HOL4→Lean port needed),
- spec review against DDI0419 (ARMv6-M ARM).

This mirrors exactly what NoCompiler did for Thumb-2 and is the methodology's proven shape. Encodings-vs-mnemonics choice: start mnemonic-level (the goal is equivalence to the `.S` sources), keep the frozen-encoding option (formal-models milestone 4.1) as an upgrade later. The assembler/linker stay in the trusted base either way.

### 2.3 Hax extraction of the Rust references

- Tool: **hax 0.4+** (`cargo binstall cargo-hax`), Lean backend = **Charon + Aeneas** pipeline (0.4 made it the main backend; 0.5, 2026-11-09, moved to Lean 4.36.0 / Charon nightly 2026-12-03). `cargo hax into lean` emits a complete Lake package (`Extraction/`, `Verification/`, `Assumptions/`); scenarios configured in `hax.toml`.
- Accepted subset: the baselines must be written to Aeneas's documented fragment — owned arrays/slices, `Result`, loops as recursion, traits OK, no raw pointers, no `extern`, no interior mutability. Both `crates/evm-ref` and `mpc-ref` were written for exactly this.
- Known issue from the sketch: `abi.rs` (`#[repr(C)]` raw pointers, `extern "C" fn` pointers) must **stay out of extraction** — model the six host ops (`sload`, `sstore`, `keccak`, `call`, `query`, `log`) as opaque Lean constants in `Assumptions/`.
- The hax/Aeneas Lean target version (4.36.0) vs. the adopted models' toolchains (guillotine-mini pins 4.36.0; powdr pins 4.31.0 + Mathlib) must be reconciled: pin the workspace's Lean toolchain once and adjust the adopted model's pin, not both directions.

### 2.4 Equivalence theorems, per component

**EVM interpreter (Thumb assembly ≡ `evm-ref` extracted ≡ adopted EVM model):**

Two-layer proof, per `formal-models.md` §3:

1. **Handler simulation:** for each opcode handler, a theorem: if the register/frame correspondence holds on entry (`r4` frame at the `evm_abi_offs` offsets, `r6` code, `r7` pc, `r5` host table), each `bl` into `arith.S` meets its spec, and each `blx` through the host table is the matching axiom — then the correspondence holds on exit, `evm_ref::step` returns the same status, and the axiom-call trace is identical.
2. **`arith.S` layer:** calling-convention spec (preserves `r4`–`r7`, 8-byte-aligned `sp`, scratch in frame); prove the u256 word ops against the same Rust functions extracted from the baseline (or matching Lean definitions). `mul`/`divmod`/`addmod`/`mulmod`/`exp` are the large ones.
3. **Dispatch:** the `evm_op_table` word is `handler+1`, `bx` enters Thumb state (bit 0 explicit — the open problem flagged in the sketch).
4. **Model layer:** the extracted `evm-ref` (completed from its current handful of opcodes to full coverage) is proven to refine the adopted EVM model restricted to the firmware's configuration (caps, no gas, host-callback semantics, sentinel/native-call extension modeled as an extra opcode class). Sentinel dispatch (`FE 53 4E 54` + id) needs its own model extension — the adopted EVM models have no concept of it.

Order the handler proofs: `PUSH1` → `ADD` (BINOP path) → `JUMP/JUMPI` → `SLOAD/SSTORE` (axioms) → `CALL/STATICCALL/DELEGATECALL` (journal + depth) → the rest. The yield/resume path (`ST_PENDING`, `evm_yield` records) must be in the dispatch theorem from the start, since `sload-pending` exercises it.

**MPC guest (RV32IM committed image ≡ `mpc-ref::rv32` extracted ≡ Sail RISC-V Lean model):**

1. Same two-layer shape: per-instruction simulation for the guest's instruction set (RV32IM without atomics/compressed), against the extracted Rust `rv32.rs`.
2. Bridge the extracted RV32IM semantics to the Sail-generated Lean model (or the hand-written one, validated differentially) — one refinement theorem, not per-instruction.
3. The guest is a *committed image* (keccak-pinned, ≤ MAX_CODE): the theorem is about the pinned bytes, so the proof is over a fixed binary, which is easier than a general program logic. A disassembly-driven instruction-coverage check (like NoCompiler's decoder sweep, but only over the encodings that appear) closes the decoder question.

**Deliverables:** a `proofs/lean/` Lake workspace (hax-generated plus handwritten), with `Checks.lean`-style axiom-footprint pinning (following powdr's and yihuang's pattern: headline theorems depend only on Lean's three standard axioms, no `sorry`), and a `docs/proofs/` trust-base document in the style of NoCompiler's `trust.md`.

---

## 3. Workstream 3 — Interpreter ≡ model, and MPC completeness + soundness

### 3.1 Part (a): interpreters equivalent to the models

This is the composition of workstream 2's theorems plus the top-level step loop:

- **EVM:** theorem `evm_exec_correct`: for every initial frame satisfying the correspondence and every host implementing the six axioms, running the assembly to a halt (or a pending yield, resumed) produces the same final frame state, status, and axiom trace as the extracted reference stepping the same program — and the extracted reference refines the adopted EVM model in the firmware configuration. The yield machinery (§1 of the plan doc) is part of the statement: pending/resume pairs compose.
- **MPC guest:** theorem `guest_correct`: the committed RV32IM image, executed under the MPC sharing layer, computes the same function of the shared inputs as `mpc-ref::rv32` on plaintext — i.e. **privacy-preserving correctness**: opening the shares of the outputs equals running the guest directly.

Both statements are forward simulations over the correspondence in `formal-models.md` §3; the new work beyond workstream 2 is the loop-level induction and the pending/resume composition.

### 3.2 Part (b): the MPC, ideally set up, is complete and private

The protocol (from `state-machine-and-mpc.md` §3–4): two parties (device + server), semi-honest, XOR shares of 256-bit words over GF(2^256) (field = carryless multiply mod x^256+x^10+x^5+x^2+1), Beaver triples for field products and for bitwise AND (256 parallel GF(2) products), triples refilled by a committed OT-extension program (Keller–Orsini–Scholl, eprint 2015/901), Floram-shape DPF-ORAM for shared RAM, key derivation as device-private input, server I/O as server-private input/output.

**Scope change (2026-12): the first proof assumes ideal triples.** Proving the OT-extension refill correct is real work with no Lean precedent; it is deferred. The base theorem is: **given triples that are uniform and correctly shared, does the MPC machine execute RISC-V programs with correctness and the necessary privacy notions?** Ideal triples do not by themselves cover memory privacy, observable control flow, or transport. The refill/OT reduction proves the assumption is realizable and lands afterwards, on its own timeline, without touching anything above it.

The planned `TripleGen` interface samples fresh independent uniform `a` and `b` on each request and sets
`c = a · b`. It XOR-shares all three words using fresh independent uniform share masks, sending each
party only its own shares. The product type distinguishes field multiplication from bitwise AND.
Algebraic correctness only needs the reconstructed triple equation; privacy also needs the sampling
and visibility conditions. The implemented opening lemma covers one gate under those conditions.

#### Phase B1 (first): interpreter correctness + privacy under ideal triples

**Definitions to formalize (Lean, not EasyCrypt — this whole stack is Lean):**

- **Completeness (correctness):** for an honest execution over any program and any shared inputs, after opening, the reconstructed register/memory/output values equal the plaintext computation's outputs — i.e. the shared machine is a **privacy-preserving two-party interpreter**: opening the output shares equals running the guest program directly on the reconstructed inputs. Unconditional (perfect correctness), stated like the MitH formalization's `completeness` lemma: `∀ program inputs, honest run ⇒ Pr[output correct] = 1`.
- **Privacy (the "necessary privacy notions" for a two-party interpreter, semi-honest):** each party's view of an honest execution — its own share, its messages (triple shares it received, opened masking values `e`, DPF keys, pipe I/O) — is simulatable from its input and output alone. For the device: the server's private input (its I/O cleartext) never appears in the device's view; symmetrically for the server. Privacy is simulation-based (exists a simulator), not a game about guessing.
- **ORAM access-pattern privacy:** the Floram read/write scan is *input-independent by construction* (it touches every sealed slot), so the store's observed access pattern is a fixed function of the memory size — a short lemma that pins this as a proved property rather than a design comment.

**The lemmas, each modular, in proof order:**

1. **Share algebra:** For bitwise triples, open the two masks `e = x ⊕ a` and `f = y ⊕ b` separately.
   The output shares reconstruct `x AND y` over the product ring `(GF(2))^256`. Carryless field
   multiplication modulo `x^256 + x^10 + x^5 + x^2 + 1` needs a separate proof.
2. **Per-opcode lifting:** each guest instruction, executed on shares with the local/Beaver decomposition (public values local; secret sums XOR; secret products via triples; shifts and XOR by public amounts local), produces shares of the correct result. This is the instruction-level induction that connects to workstream 2's RV32IM model: the lifted semantics must match the same RV32IM semantics `mpc-ref::rv32` was proved against.
3. **Composition:** induction over the program: the shared machine after n steps is a valid sharing of the plaintext machine after n steps (completeness), and the message transcript is simulatable (privacy). The Floram/ORAM interaction composes through lemma 1 plus the access-pattern lemma.

**Deliverable of B1:** `proofs/lean/mpc/interp/` — the ideal-triples interface, the three lemmas, the top theorem `mpc_interp_correct` + `mpc_interp_private`, and a `Checks.lean` axiom-footprint pin.

#### Phase B2 (after B1): triples from OT extension — the refill reduction

- **What B2 proves:** the committed refill program (semi-honest characteristic-2 triple generation from OT extension, Keller–Orsini–Scholl, eprint 2015/901) produces triples satisfying the `TripleGen` interface of B1 — uniform shares with `c = a·b`, plus the privacy of the generation transcript folded into the same simulator argument.
- **Method:** formalize the semi-honest OT interface (CORR + obliviousness) as the new cut line, prove KOS-style triple generation against it, then either (a) take the OT idealization as an assumption backed by the published KOS proof, or (b) continue the reduction into the OT-extension construction itself (base OTs from a keyless primitive + IKNP-style extension) — (b) is the long pole and is optional; (a) already makes the whole stack rest only on OT idealizations, which is the standard position in the verified-MPC literature.
- **Why this can wait:** B1's theorem statement is unchanged whether triples come from an ideal dealer or from KOS — the interface is the seam. B2 slots in without re-proof above it.

**Prior art to lean on:**

- EasyCrypt MitH formalization (Almeida et al., eprint 2021/1149, CCS 2021): completeness/soundness/ZK defined as games, reduction to MPC correctness + commitment binding — the definitional template transfers even though the prover differs, and its treatment of the underlying MPC as an idealized component is exactly the B1 cut.
- SRI's BGW formalization in EasyCrypt (same group): MPC security notions formalized.
- The plan keeps the same modular structure: an abstract "MPC protocol" interface + the concrete 2-party XOR instantiation.

**Scoping honesty:** no public Lean formalization of a 2PC/OT-extension protocol was found. The nearest artifacts are EasyCrypt. The prover stays Lean throughout (Option A from the previous draft, unchanged); the B1/B2 split only moves the OT cut later in time, not to another tool.

---

## 4. Sequencing and dependencies

Progress (2026-12-17; see the [checkpoint](lean-proof-tasks/checkpoint.md)):

- Phases 0–2: Rust 1.100.1 and both Hax extraction packages build.
- Phase 3: Pinned guillotine-mini is imported. STOP, explicit INVALID, JUMPDEST, complete PUSH1, and ADD
  and MUL success and underflow have checked reference-to-model proofs. EOF agrees; truncated PUSH1 differs.
  With two operands but insufficient model gas, the EVM model rejects MUL while the Rust reference runs it.
  The extracted jump-target scan agrees with the model table. With two operands and sufficient model gas,
  JUMPI agrees for all target words, including oversized ones, when the code fits in the reference's
  32-bit address space. With fewer than two operands, both interpreters report underflow before checking gas.
  JUMP now has the same decoder/table agreement: valid and invalid destinations, oversized words, and empty-stack
  underflow are proved, and `CheckedBlock.prepend_jump` composes valid forward and backward jumps. Below eight
  model gas only the model rejects JUMP; the reference has no gas meter. NOT is implemented as XOR with a proved
  all-ones word: its extracted step agrees with the model on success and empty-stack underflow, and composes into
  checked traces. Below three model gas only the model rejects NOT. BYTE selects a big-endian byte through the
  proved 32-bit decoder: the model's shift-and-mask form equals the reference's direct array read, indices ≥ 32
  or oversized yield zero on both sides, and underflow and trace composition are checked. EQ and ISZERO scan 32
  big-endian bytes: their extracted loops decide decoded equality and decoded zero, the reference steps push the
  Boolean word, and the model bridges cover success, underflow, out-of-gas, and checked-trace composition. AND
  and OR share a generalized byte-wise loop lemma (`BitwiseReference`), with the same success, underflow,
  out-of-gas, and checked-trace coverage. LT and GT compare the big-endian byte lists through a
  single forward scan (`words_lt`), with the same success, underflow, out-of-gas, and checked-trace
  coverage. SLT and SGT branch on the top sign bit (`words_slt`) and otherwise reuse that scan, with the
  same coverage. SIGNEXTEND scans the high 31 index bytes, then fills the leading value bytes
  with the sign replicate; the byte-level specification is related to `Word.signextend` through a
  big-endian value lemma, with the same success, underflow, out-of-gas, and trace coverage. POP discards
  the top word with the same success, underflow, out-of-gas, and trace coverage. PUSH0 (`0x5f`) was missing from the reference while the firmware and model both executed it; the
  reference now pushes zero, and success, pre-SHANGHAI rejection, stack-limit behaviour, and trace
  composition are checked. PC (`0x58`) was also missing from the reference and is now implemented as the firmware's 32-bit
  `evm_push_u32` word; success and trace composition are checked, with the model agreement restricted to
  PCs below 2^32. CODESIZE (`0x38`) was also missing from the reference and is now implemented the same
  32-bit `evm_push_u32` way; success and trace composition are checked, with the model agreement
  restricted to code lengths below 2^32. DUP1..16 and SWAP1..16 are implemented in the reference (mirroring the firmware's
  `op_dup`/`op_swap`); the extracted `dup` and `swap` both have short-stack, success and step-unfolding lemmas (`reference_dup_*` / `reference_swap_*`); the Guillotine model bridges are pending. The remaining opcode, host, and sentinel paths are open.
- Phase 4: The pinned Sail I/M instruction fragment builds with RV32 platform parameters. Signed comparison and
  the XOR execution clause pass the standard axiom audit. The XOR decoder and register indices agree; the decoder
  adds one upstream platform query to its audit. The extracted XOR step preserves the full integer-register
  relation with sequential Sail. Fetch, PC retirement, and the remaining instructions are open.
- Phases 5–7: Byte dispatch through STOP return, the byte-mode EOF return, and byte and threaded
  dispatch through JUMPDEST are checked from explicit cutpoints. The projected byte-mode PUSH1 effects agree with the
  reference on successful and truncated inputs below the applicable limits. The clear and copy loops compose
  to write the extracted stack word in disjoint byte memory. The slot arithmetic and full live-stack relation
  are checked after frame loads and immediate fetch. From the projected truncated PUSH1 outcome, `DONE`
  and `evm_halt` return status 2 through the interpreter epilogue. Projected byte-mode JUMPI composes bitmap
  construction, operand copies, and branch selection. Separate tail lemmas cover continuation and error return.
  For taken threaded JUMPI, a matching bitmap and populated image connect ordered validation through
  `DONE` and nonpaged `NEXT` to JUMPDEST dispatch. Paged execution and actual image construction remain open.
  The projected ADD path copies both operands, adds in place, and pushes the exact extracted Rust result.
  Ordered frame reads and height stores agree with the resolved body under disjointness premises.
  Both short-stack cases match Rust at the body level. The projected tail reaches the tagged
  continuation or returns the error through the interpreter epilogue, assuming saved slots and
  resolved literals. The helper ABI and full firmware theorem remain open. The projected MUL writeback
  agrees with the complete extracted Rust word operation under scratch separation. The MUL stack body
  and ABI remain open.
- Phase 8a: The extracted RV32 runner fetches and executes programs of up to 10,000 XOR, XORI, ORI,
  and ANDI words from PC zero without consuming triples. The registers reconstruct to the clear
  execution, and each party can replay its final register file from its own initial register bytes.
  Bounded runs that also include register AND reconstruct correctly for every ideal sample sequence
  with one triple reserved per AND, as determined by the public words. The runner returns the exact
  unused suffix. Encoded ideal samples couple modeled messages and
  observer registers for a single step when both runs take the private AND path. The circuit model
  proves simulation with authorized final openings; run-level guest privacy and transport remain open.
- Phase 8b: OT refill remains deferred as agreed.

Run `scripts/check-lean-proofs.sh` to build both packages, check modeled assembly slices against source, and audit
in-repo claims. Run `scripts/check-sail-rv32.sh` against the generated model to check the separate Sail bridges.

```text
Phase 0   Rust 1.85 → 1.100.1                                (days)
Phase 1   Lean toolchain + workspace scaffold (proofs/lean/)  (days)
Phase 2   Hax extraction of evm-ref + mpc-ref                 (days–weeks; unblocks everything below)
Phase 3   Adopt EVM model (guillotine-mini) + config fork     (weeks)
Phase 4   RISC-V: Sail→Lean RV32IM export + rv32.rs bridge    (weeks)
Phase 5   Thumb fragment semantics + 3-way validation         (months — the research step)
Phase 6   Handler-by-handler equivalence (evm.S, arith.S)     (months, parallelizable per opcode)
Phase 7   Loop-level theorems: evm_exec_correct, guest_correct (weeks after 6)
Phase 8a  MPC interpreter under ideal triples: B1 correctness + privacy
                                                              (months; starts at Phase 2 — independent
          of Phases 3–7 except for the RV32IM model they share)
Phase 8b  Triple generation from OT extension: B2 refill      (longer; after B1's interface exists;
          re-proves nothing above the TripleGen seam)
```

Parallelism: Phase 8a is independent of 3–7 until the final composition, and is the recommended first MPC focus per the 2026-12 scope change: prove the two-party interpreter (correctness + privacy) before touching triple generation. Phase 8b depends only on 8a's `TripleGen` interface, not on its proofs, so it can start as soon as the interface is written, but is expected to take longer and may proceed on a separate track. Phase 6 is per-opcode parallelizable (AI-assisted proof generation per the hax 0.4 blog's thesis). The critical path is Phase 5 → 6 → 7.

## 5. Trust base (what stays assumed)

1. Lean kernel + standard axioms (`propext`, `Quot.sound`, `Classical.choice`) — pinned via a `Checks.lean` axiom-footprint audit.
2. The adopted EVM model (guillotine-mini commit) — mitigated by its 210 conformance-validated theorems; the firmware uses its subset.
3. The RV32IM semantics — mitigated by differential testing vs Sail emulator + QEMU.
4. The project-owned Thumb fragment semantics — mitigated by QEMU + Fox M0 oracle + DDI0419 review.
5. The assembler/linker (GAS encodings, literal pools, `symbol+1`).
6. The six host axioms (keccak, Merkle, storage, precompiles, ChaCha stay outside — per the README boundary).
7. The **TripleGen idealization** (B1 cut): triples are assumed uniform and correctly shared. Phase 8b reduces this to the OT-extension construction; the OT interface itself (CORR + obliviousness) is the remaining idealization, optionally reduced further in (b).
8. QEMU-vs-chip gap (MPS2-AN385 / cortex-m3 model) — unchanged from today.

## 6. Decisions (resolved 2026-12)

The six open questions from the review draft are resolved as follows. They are kept here as a decision record, not as open items.

1. **EVM model choice — guillotine-mini's `spec/lean` (§2.2).** Pinned as a Lake dependency at `c2fed4b3061f6626e73ac26eeedcaf2fba8b286f`. This executable model supports the journal/revert, EIP-150, and STATICCALL semantics needed by later proofs. Powdr's `evm-semantics` stays the named fallback.
2. **Thumb semantics — mnemonic-level fragment (§2.2).** A project-owned Lean semantics over the ~30 instruction forms `formal-models.md` §3 lists, validated three ways (QEMU differential steps, Fox's HOL4 `NextStateM0` as oracle, DDI0419 spec review). Frozen-encodings-from-disassembly remains an optional later upgrade, not the baseline.
3. **MPC phasing — B1 first, B2 later (§3.2).** Confirmed. The first MPC deliverable is the two-party interpreter proved correct and private under the `TripleGen` idealization; the OT-extension refill reduction follows on its own timeline. Cut depth for B2: stop at the **OT interface as the permanent idealization** (recommended); going into IKNP/base-OTs is optional further work, not committed.
4. **`evm-ref` completion — confirmed.** `crates/evm-ref` grows to cover all implemented opcodes, including sentinel dispatch, rather than spawning a second baseline. It remains the single extraction target for the EVM handler proofs.
5. **Rust pin — upgrade now.** Workstream 1 proceeds to 1.100.1 immediately (Phase 0); no hold for proof-toolchain pin settling. The Lean-version reconciliation in §2.3 happens on the Lean side (one Lean toolchain for the whole `proofs/lean/` workspace, adjusting the adopted models' pins), and does not gate or gate on the Rust bump.
6. **Proofs live in this repo — monorepo `proofs/lean/`.** The proofs are derived from the code they certify and must track it: when `evm.S` changes, its handler theorems must fail or be updated in the same change. The hax default layout (`Extraction/` regenerated, `Verification/` handwritten, `Assumptions/` models) is the layout. This is a deliberate choice against declaring a breakaway compartment: the proof tree is not a hydra compartment guarding an asset by implementation diversity — its value is that it is bound to this exact code. If a component later needs the compartment property (e.g. the MPC algebra spun out for external reimplementation), extract it at that point with its SPEC.md; the `TripleGen`/OT interface seams (§3.2) are already the natural cut lines.

## Sources

- Rust: [1.100.0 release notes](https://blog.rust-lang.org/2026/11/12/Rust-1.100.0/), [1.100.1](https://blog.rust-lang.org/2026/11/27/Rust-1.100.1), [release notes index](https://doc.rust-lang.org/1.100.0/releases.html), [thumbv6m target page](https://doc.rust-lang.org/stable/rustc/platform-support/thumbv6m-none-eabi.html)
- Hax: [pereq.dev/hax](https://pereq.eu/hax), [0.4 release post](https://hax.cryspen.com/blog/2026/09/29/hax-04-easier-to-install-and-configure-and-a-new-lean-backend/), [manual](https://hax.cryspen.com/manual), [changelog](https://github.com/pereq-dev/hax/blob/main/CHANGELOG.md), [ePrint 2025/142](https://eprint.iacr.org/2025/142)
- EVM models: [guillotine-mini spec/lean](https://github.com/evmts/guillotine-mini/blob/main/spec/lean/README.md), [powdr-labs/evm-semantics](https://github.com/powdr-labs/evm-semantics), [Philogy/LeanEVM](https://github.com/Philogy/LeanEVM), [NethermindEth/EVMYulLean](https://github.com/NethermindEth/EVMYulLean), [yihuang/evm-interpreter-verified](https://github.com/yihuang/evm-interpreter-verified), [Formal Land revm report](https://formal.land/reports/2026-02-15_revm-formal-specification.pdf), [powdr yul-compiler blog](https://powdr.org/blog/yul-compiler)
- RISC-V: [opencompl/sail-riscv-lean-executable](https://github.com/opencompl/sail-riscv-lean-executable), [opencompl/riscv-lean](https://github.com/opencompl/riscv-lean), [Lindy Labs article](http://lindylabs.net/articles/risc-v-semantics-lean), [riscv/sail-riscv lean_emulator](https://github.com/riscv/sail-riscv/blob/master/lean_emulator/README.md)
- Thumb: [HOL4 m0 model](https://github.com/HOL-Theorem-Prover/HOL/tree/develop/examples/l3-machine-code/m0), [Campbell & Stark FMICS 2014 / SCICO 2015](https://homepages.inf.ed.ac.uk/bcampbe2/rems/scico2015.pdf), [h5i-dev/NoCompiler thumb2 audit](https://github.com/h5i-dev/NoCompiler/blob/main/docs/audit/thumb2-isa.md) + [trust.md](https://github.com/h5i-dev/NoCompiler/blob/main/docs/trust.md), [DDI0432C](https://support.arm.com/documentation/ddi0432/c/programmers-model/instruction-set-summary)
- MPC verification: [MitH in EasyCrypt, ePrint 2021/1149](https://eprint.iacr.org/2021/1149.pdf), [SRI high-assurance-crypto](https://github.com/SRI-CSL/high-assurance-crypto), [KOS OT extension ePrint 2015/901](https://eprint.iacr.org/2015/901), [Floram ePrint 2017/827], Duoram (USENIX Sec 2023)
- In-repo: `docs/sketches/formal-models.md`, `docs/plans/state-machine-and-mpc.md`, `README.md`, `crates/evm-ref`, `crates/mpc-ref`
