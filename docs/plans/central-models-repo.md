# Plan: a central models repository for all ISAs, circuits and program verification

Status: accepted decisions (2026-12-29) — `mythdao-gh/lean-models`, Lean v4.35.0,
pinned `[[require]]` deps, Lean only, no compartments, the central repo owns the
shared gate, and reversible binary circuits start here. Nothing has been created
or moved yet.

### Decisions taken

| # | Question | Decision |
| --- | --- | --- |
| 1 | Name / location | `mythdao-gh/lean-models` |
| 2 | Lean toolchain | v4.35.0 |
| 3 | Vendoring vs. depending | pinned `[[require]]` (no vendored copies) |
| 4 | Boundary | Lean only; **no compartments** — the repo has external (pinned) deps, so a single package with submodules, not a multi-package breakaway layout |
| 5 | Headless gate | yes — the central repo owns the shared axiom gate |
| 6 | Reversible binary circuits | yes — they start here as `Circuit/Rev` |
| 7 | Cryptographic primitives | shared and researched across every target: canonical models (keccak256, SHAKE, Poseidon, MAYO, SPHINCS+, ChaCha20-Poly1305, secp256k1) live in one `Crypto/` layer |

## 0. What is being asked for

One repo under `mythdao-gh` that holds **all** the ISA semantics, circuit
semantics and reusable verification libraries, so that:

- many repos share one source of truth for common code (machine semantics,
  byte/bit lemmas, range-loop induction, array/Vec reductions, circuit
  composition);
- the models can be **auto-researched** against (one place to search, diff and
  test-drive models, instead of a copy per repo);
- **complex programs** (pico-evm's firmware, an EVM interpreter, a Yul verifier,
  an RV32 guest) can be modelled and certified in those languages;
- **logic is shared between languages** (EVM ↔ Yul ↔ Thumb ↔ RISC-V, and
  circuit ↔ ISA) so a program can be optimized for **gas** and/or **code size**
  even when large, by composing small certified snippets into a larger certified
  program and minimizing the TCB.

## 1. What exists today (the survey)

| Repo / path | ISA / circuit content | Lean toolchain | Notes |
| --- | --- | --- | --- |
| `pico-evm` (`crates/evm-ref/proofs/lean/evm-ref`, `EvmRef/Verification`) | EVM single-frame bridge to `EvmSpec` (guillotine-mini); Thumb-1 handler proofs; byte-memory/stack models | v4.35.0 | ~17.8k lines of verification Lean; **the largest body of reusable proof material** (37 modules) |
| `pico-evm` (`crates/mpc-ref/proofs/lean/mpc-ref`, `MpcRef/Verification`) | RV32IM guest + MPC algebra (XOR shares, Beaver triples, DFA/byte circuits, Sail comparison) | v4.35.0 | bitwise circuits, ideal dealer/masks, register logic |
| `revold` (`lean/Revold`) | WebAssembly → SMIR → FMIR → **Clean** circuits; `Circuit/*` | v4.35.0 | ~24.5k lines; the WASM and circuit lowering stack |
| `mpmq` (`proofs/lean-evm`) | **Yul** → EVM verifier (MAYO) with a Yul bridge; pinned to `yul-compiler` | v4.33.0 | ~12.2k lines of Yul-shaped Lean |
| `mythos` (`lean/MythosStep`, `proofs/lean`) | MBC-1 VM step + Clean circuits | v4.35.0 | MBC-1 is a custom register machine |
| `riotricks` (`PLAN.md`) | **reversible binary circuits** (`RRC_{n,m}`), local-mixing/TDP pipeline | — | currently a plan only; no Lean yet |
| `pico-evm` (`docs/sketches/formal-models.md`) | the survey of public models (Sail RISC-V, Fox HOL4 ARMv6-M/M0, ASL/ASLp, Isla, CompCert, Clean) | — | the reference research note |

Concretely shared-able material already exists in several repos, duplicated:

- `beVal` / big-endian byte folds, `foldl_shift`, `folld_zeros`, `bytesToNat`
  (pico-evm `SignExtendModel`, `PushImmediateReference`, `Guillotine.PushModel`);
- byte/bit range loops (`rangeFrom`, `next_lt`, `BitwiseReference`'s loop
  induction);
- `Aeneas`/`Hax` reduction lemmas (`vec_len_ok`, `vec_index_ok`,
  `uscalar_sub_val`, `u8_sub_val`, `slice_get`, `Stream`/`Array.set` lemmas);
- axiom-gate scripts (`scripts/check-lean-proofs.sh` in pico-evm — the
  `collectAxioms` pattern that pins `[propext, Quot.sound, Classical.choice]`);
- `ThumbByteLoop` memory primitives (`copy_at`, `zero_at`, `copy_outside`).

Lean toolchain skew today: `v4.35.0` (pico-evm, revold, mythos) and `v4.33.0`
(mpmq). Settled: the central repo is **v4.35.0**; `mpmq` migrates before it can
depend on the central repo.

## 2. What should be centralized (the settled design)

### 2.1 Layering: one repo (`mythdao-gh/lean-models`), one package

Per decision 4 there are **no compartments**: the repo is a single Lake package
(`LeanModels`) with submodules, because it already has external (pinned) deps.
The directory layout is only module structure, not a package boundary:

```
lean-models/
  LeanModels/
    Semantics/
      Arch/
        Evm/          -- the adopted guillotine-mini bridge + decode/stack/memory models
        Yul/          -- the Yul fragment used by the MAYO verifier
        Thumb/        -- the ARMv6-M/Thumb-1 fragment (project-owned; Fox M0 oracle)
        RiscV/        -- the Sail RV32IM Lean export (pinned [[require]])
        Wasm/         -- Revold's L0 subset
        Mbc1/         -- Mythos MBC-1
      Circuit/
        Clean/        -- FormalCircuit-style soundness/completeness contracts
        Rev/          -- reversible binary circuits (RIO/local-mixing, RRC)
      Crypto/         -- canonical primitive models, shared across targets (see 2.6)
      Common/         -- the shared lemma library (see 2.3)
    Automation/
      gate/           -- the shared axiom gate (see 2.3.6)
      registry/       -- model registry + coverage matrix + conformance vectors
```

The package pins external deps by rev via `[[require]]` (as pico-evm already
does for `aeneas`, `hax`, `guillotine-mini`): `guillotine-mini` (EVM model),
Sail RV32 (`sail-riscv` Lean export), and any Circuit/Clean dependency. Nothing
is vendored.

### 2.2 What is centralized vs. what stays put

| Centralize | Keep in the host repo |
| --- | --- |
| ISA semantics (`EvmSpec` bridge, Sail export, Thumb fragment, Yul fragment, WASM subset, MBC-1) | the proof of a *specific* program's handlers (e.g. pico-evm's `op_dup`/`op_push` lemmas) |
| `Common` lemma library (byte folds, range loops, array/Vec reductions, `collectAxioms` gate) | extraction artifacts (`EvmRef/Extraction`, `MpcRef/Extraction`) |
| circuit contracts (`FormalCircuit` composition, reversibility) | repo-specific reference (Rust) code and Hax config |
| the "shared logic between languages" bridges (EVM↔Yul↔Thumb↔RV32; ISA↔circuit) | the program itself (pico-evm firmware, MAYO verifier) |
| the model registry / coverage matrix / conformance vectors | per-repo CI scripts that call the central gate |

The central repo owns *the language*, never *the program*. A host repo
depends on it by a pinned rev (the existing `lakefile.toml` `[[require]]`
mechanism already used for `aeneas`, `hax`, `guillotine-mini`).

### 2.3 The shared lemma library (`ModelSemantics/Common`)

Concrete candidates, all already written somewhere:

1. **Byte / big-endian**: `beVal`, `beVal_append`, `beVal_lt`,
   `foldl_shift`, `foldl_zeros`, `bytesToNat`, `fromBE/fromLE` conversions.
2. **Loop induction**: range-loop harness (`rangeFrom`, `next_lt`,
   `next_val`), `BitwiseReference`'s `zipBytes`/`take_set` pattern.
3. **Aeneas/Hax glue**: `vec_len_ok`, `vec_index_ok`, `uscalar_sub_val`,
   `u8_sub_val`, `slice_get`, `Array.set_val_eq` wrappers, `UScalar.le_equiv`
   bridge.
4. **Byte memory**: `ThumbByteLoop` (`copy_at`, `zero_at`, `copy_outside`).
5. **Circuit composition**: `FormalCircuit` `SubCircuit` propagation of
   soundness/completeness; reversible-gate permutation lemmas.
6. **Axiom gate**: the `collectAxioms` harness + the pinned acceptable-axiom
   set, so every consumer's CI is one command.

### 2.4 Cross-language sharing (the point of the exercise)

Two directions:

- **Vertical (ISA ↔ circuit)**: a small certified snippet (e.g. a 32-byte
  big-endian compare, a limb add, a copy) has *one* Lean spec and several
  instantiations — an EVM bytecode model and a Clean circuit — both proved
  against that spec. Optimizing for gas then becomes: search the library of
  certified snippets, compose under the shared spec, and re-check via the
  composition theorem instead of re-proving.
- **Horizontal (EVM ↔ Yul ↔ Thumb ↔ RV32)**: the common data model (bytes,
  words, memory, stack) is defined once; each ISA instantiates it. pico-evm's
  `EvmSpec` bridge and `mpmq`'s Yul bridge already meet at the same word/
  memory shape; the Thumb byte-memory model in pico-evm is the same shape again.

This is what makes *large programs like Clean* tractable: the TCB is the shared
spec + the kernel; each snippet is a small checked lemma; a program is a
composition.

### 2.5 Large-program optimization (`optimize`)

The optimization loop the repo should enable:

1. a certified snippet library (size + gas cost annotated in the snippet's
   contract);
2. a **composition** theorem: if `A` and `B` are certified for specs `S_A`,
   `S_B`, then a composition `A;B` is certified for the composed spec;
3. a search pass (auto-research) over snippets that improves gas/code size
   while preserving the certified spec;
4. a re-check: the optimized program re-verifies by composition, so the
   **TCB does not grow** with program size.

Each optimization pass must either (a) be proven in Lean (a certified rewrite),
or (b) be untrusted and followed by a Lean re-check. This is the Clean /
Revold "untrusted pass, checked result" discipline.

### 2.6 Cryptographic primitives (`Semantics/Crypto`)

The primitives the programs implement have canonical models and should be
shared and researched across **every target** (EVM, Yul, Thumb, RISC-V, WASM,
MBC-1, circuits), instead of being re-modelled per language:

| Primitive | Canonical spec today | Targets |
| --- | --- | --- |
| keccak256 | EvmSpec / pico-evm host boundary | EVM, Yul, Thumb |
| SHAKE / SHA-3 | MAYO/SPHINCS+ dependencies (`mpmq`, `mythos`) | Yul, Clean, Mythos |
| SHA-256 | SPHINCS+ / MBC-1 | Clean, circuits |
| Poseidon | `revold` / Clean circuit hashers | circuits |
| MAYO | `mpmq` Rust golden model | Yul, circuits |
| SPHINCS+ | `gorks/leanVM` leanSPHINCS | MBC-1, circuits |
| ChaCha20-Poly1305 | pico-evm host boundary | Thumb, RV32 |
| secp256k1 | separate (ZKP ECC) | circuits |

Layout: one canonical spec per primitive in `Crypto/`, and each ISA/circuit
instantiates it. This also documents the six host axioms in pico-evm's trust
base (§5 of `lean-proof-stack.md`) in one place: keccak, Merkle, storage,
precompiles, ChaCha, and the TripleGen cut.

## 3. Auto-research support

- a **model registry** (YAML/JSON) listing each ISA model: source repo/rev,
  fragment coverage, toolchain pin, conformance status, known gaps;
- a **coverage matrix**: opcode × model × proof status, generated from the
  repo itself (the axiom gate + per-opcode theorem names);
- **conformance vectors** in the repo (per ISA: decoded instructions, expected
  states), runnable against both the Lean model and the host implementation;
- **one searchable corpus**: the shared lemma library indexed by signature, so
  an agent searching for "big-endian fold lemma" finds it once.

## 4. Decisions (resolved)

All decisions are settled — see the table at the top of this document.
Consequences worth restating:

- **`mythdao-gh/lean-models`** is the name; **Lean v4.35.0** the toolchain.
  `mpmq` (v4.33.0) is the only repo that must migrate before depending on it.
- **Pinned `[[require]]`**, not vendored: `guillotine-mini` and Sail RV32
  remain external deps pinned by rev, exactly as pico-evm does now.
- **Lean only**. The Rust references (`evm-ref`, `mpc-ref`, MAYO Rust) stay in
  their programs; the central repo holds Lean.
- **No compartments.** Single Lake package with submodules; the external pinned
  deps mean a multi-package breakaway layout does not apply.
- **The central repo owns the shared axiom gate**; host repos call it.
- **Reversible binary circuits** (`riotricks` / `RRC_{n,m}`) start in
  `Semantics/Circuit/Rev`.
- **Cryptographic primitives** are shared across targets in
  `Semantics/Crypto` (canonical model per primitive; see 2.6).

## 4b. Implementation status (2026-12-29)

Created and pushed: `https://github.com/mythdao-gh/lean-models` (commit
`1a55778`).

Delivered in the scaffold:

- `lakefile.toml` (single package `lean-models`, v4.35.0, external deps pinned
  by rev via `[[require]]`), `lean-toolchain`, `README.md`.
- `LeanModels/Semantics/Common/Bytes.lean` — seeded shared library:
  `value`/`value_append`/`value_lt`/`value_zeros`, `beVal`, `foldl_shift`,
  `beVal_append`, `beVal_zeros`, `beVal_eq_value_reverse`, `beValFrom_*`.
- `LeanModels/Semantics/Common/Loop.lean` — `rangeFrom`, `foldl_range_congr`,
  `foldl_range_split`, `foldl_const_eq`/`foldl_range_const`.
- `LeanModels/Semantics/Common/ArrayLemmas.lean` — `list_set_of_ge`,
  `list_set_set_comm`, `list_set_length`.
- `LeanModels/Semantics/Arch/{Evm,Yul,Thumb,RiscV,Wasm,Mbc1}/Ops.lean`,
  `Circuit/{Clean,Rev}/Ops.lean`, `Crypto/Ops.lean` — namespace stubs with the
  canonical source recorded; `Crypto.Primitive` enumerates the shared
  primitives and their targets.
- `LeanModels/Automation/Registry.lean` — machine-readable registry (16
  entries).
- `scripts/check-lean-models.sh` — the shared axiom gate (build + `collectAxioms`
  over the 10 seeded theorems); passes.
- `docs/central-models-repo.md`, `docs/conformance.md`.

Done (2026-12-29, commit `346ea42`): `crates/evm-ref/proofs/lean/evm-ref`
pins `lean-models` as a `[[require]]` at rev `ca9914d…` and the manifest was
updated in place (`lake update lean-models`; mathlib is not re-resolved, and
`lean-toolchain` stays v4.35.0 — note `lake update` does flip the toolchain as
a side effect, so restore it after updating). `EvmRef/Verification/Guillotine.lean`
now imports `LeanModels.Semantics.Common.Bytes` and its `foldl_shift` /
`foldl_zeros` are one-line applications of the shared `foldl_shift_map` /
`foldl_zeros_map` lemmas. The full pico-evm gate passes (EvmRef 1879 jobs,
MpcRef 1858).

Remaining: `mpc-ref` has no pin yet (its Lake package does not depend on
mathlib, so this is smaller); `ThumbAdd.value` is still a local definition
because the file is a Lean `module` and the shared module is not (convert one
of them to make the alias possible); `SignExtendModel.beVal` and
`PushImmediateReference` still carry their own copies of the byte lemmas.

## 5. What this plan deliberately does not do

- It does not move any repo code now.
- It does not merge pico-evm / revold / mpmq / mythos: each stays its own
  repo and depends on the central one.
- It does not claim any ISA model is adopted until its conformance vectors
  pass and its axioms are gated.

## 6. Coordination log (2026-12-29)

lean-models moved to `leanprover/lean4:v4.38.0-rc2` (commit `0518f94`), which
also enabled the pinned DyLean require (`BobDyLean/dylean` rev `14b8969c…`,
215 jobs) and its bridge (`Semantics/Contract/DyLeanBridge.lean`); `.lake/` is
now gitignored.  Per-repo results from the pi-link rollout:

| repo | Lean pin | lean-models | 4.38 status |
|---|---|---|---|
| pico-evm / evm-ref | 4.35.0 | pinned (`ca9914d`), shared byte lemmas in use | pending coordinated bump (aeneas/hax/mathlib all at 4.35) |
| pico-evm / mpc-ref | 4.35.0 | not yet pinned | pending (same toolchain deps) |
| lean-models | **4.38.0-rc2** | — | done |
| revold | 4.35.0 | will pin once `Arch/Wasm` has real content; offers to seed `Arch/Wasm` + `Smir` | **blocked on Clean 4.38 tag** (Clean newest v4.35.0; mathlib/aesop/etc. all inherited from Clean) |
| mpmq / lean-evm | 4.33.0 | wants Crypto MAYO/SHAKE + generic lemmas; Yul types re-exported from powdr yul-semantics, never redefined | **blocked on yul-compiler 4.38 commit** (yul-evm-compiler @330923e pins 4.33.0 + mathlib + yul-semantics) |
| mpmq / mayo-core, specs/mayo | 4.35.0 | as above | blocked on hax-lean supporting 4.38 |
| mythos (MythosStep, proofs/lean) | 4.35.0 | asked; awaiting answers | pending |
| attest (mythdao-gh/attest, via blobvernance) | **stays 4.35.0** | no lakefile; harness-invoked binaries | **deliberately not bumped**: `leanexport` landed in core at 4.35.0, `checkerProgramId` is the leanchecker image id (a bump changes `statementId` domain in `LeanProofRegistry`), `statementDigest` covers `leanVersion`, and measured instruction counts are binary-specific |

Agreed ordering: lean-models on 4.38 now; revold bumps when Clean tags 4.38;
mpmq bumps after powdr yul-compiler has a 4.38 commit (then hax-lean for
mayo-core/specs); attest stays 4.35.0.  Disk caveat raised with mpmq: a second
full mathlib rebuild (~8 GB) does not fit at ~5 GiB free, so one of
`~/.cache/mayo-core-lake` (8.3G) / `mayo-evm-lake` (8.1G) / `uv` (4.0G) /
`mathlib` (3.0G) needs clearing before a bump build.

## 7. 4.38 bump — pico-evm work in progress (not committed)

Attempted in the working tree of `crates/evm-ref/proofs/lean/evm-ref` (changes
not committed; revert with `git checkout`):
- `lakefile.toml`: hax `v0.3.41`→`v0.3.48`, aeneas `build-2b9e3ea`→`319272b`,
  lean-models `ca9914d`→`d8caf15` (4.38 main).
- `lean-toolchain`: v4.38.0-rc2.
- Patches applied from lean-models: `aeneas-4.38.patch`,
  `hax-lean-4.38.patch`, `guillotine-mini-4.38.patch`.

What builds: **mathlib v4.38.0-rc2 (with prebuilt cache), EvmSpec (23 jobs),
aeneas (3660 jobs), hax CoreModels + Hax (3737 jobs)** — the whole toolchain
stack works on 4.38 now.

What fails, in pico-evm's own proofs:
1. `StopRefinement.lean:2231` and `:2306` — two `change` tactics whose pattern
   no longer matches: under the new aeneas, `core.iter.traits.iterator.iter_any`
   (a `let (b,_) ← …` bind) is no longer definitionally equal to the
   `iter_any_loop` form the pattern asserts. Fix: use the `iter_any` equation
   or rewrite via `iter_any` instead of `change`.
2. `ThumbMulMemory.lean:169,188` — heartbeat timeout (200000) in `rowsMem_reads`
   / `rowsMem_outside` after the `change` unfolded `rowsMem` differently; raise
   `set_option maxHeartbeats` or restate the `change`.

So the remaining work is two files / four sites in pico-evm; the dependency
stack is done. `mpc-ref` has not been tried on 4.38 (same deps).
