# Plan: EVM-resident post-quantum signing and verification, with a pluggable LWE core

Status: accepted decisions (2026-12-31), with implementation progress recorded
below. Where this plan disagrees with `docs/plans/state-machine-and-mpc.md` or
`docs/plans/lean-proof-stack.md`, those files still win for the parts they
already decide; this plan adds a workstream that uses the same machinery
(sentinel, pending/resume, code windows, sealed storage, evm-build pin
libraries, the Lean proof tree).

### Implementation status (2026-12-31)

| Milestone | State |
| --- | --- |
| M0 `crates/lwe-core` | **done** — `Params`/`Op`/`Image` (64-byte header PIC format), ML-DSA ring ops (`ntt`, `invntt_tomont`, `pointwise_montgomery`, `montgomery_reduce`, `reduce32`, `power2round`, `decompose`, `make_hint`, `use_hint`) bit-exact against pq-crystals/dilithium (commit `bfb966e`). |
| M1 host reference | **done** — `shake.rs` (SHAKE128/256 over keccak-f[1600]) and `mldsa44.rs`: keygen from 32-byte seed, deterministic `sign_pre` (`rnd = 0^32`), `verify_pre`, pre-hash wrapper `M' = 0x01 || len(ctx) || ctx || OID || PH(M)`; pk/sk/sig bit-exact against the C reference (commit `9caed5d`). |
| M1 EVM signer/verifier | **done in QEMU** — `MldsaSigner` deterministically produces the exact 2,420-byte frozen HashML-DSA-44 signature on attempt four with 60 hints; `MldsaVerifier` accepts it and rejects a modified message. Contracts share checked Solidity helpers and use `ShakeNative` over `KECCAKF1600` plus the PIC core; the original Solidity permutation remains as the chain fallback. |
| M4 device LWE core | **implementation passing; hardware measurement open** — the frozen prototype is in `docs/prototype/lwe-device-44a55fd/`. On `feat/lwe-m4`, an 8,220 B image provides 14 bit-exact relocation-free entries, including norm and hint-count modes and full-signature packing. The 55,188 B CoreArena pages 512-byte windows; native id 3 supports manifest calls, PARAMS, chunked LOAD/READ, caller-restricted secret reads, and restricted publish. M4-only, default, and combined prototype+M4 QEMU suites pass. Hardware cycle measurement and the Lean/security tracks remain open; emulated cost is recorded in `docs/plans/lwe-m4-cost.md` and the remaining work in `docs/plans/lwe-m4-implementation.md`. |
| M1b return data | not started — a full nested 7,856 B return spans 246 32-byte pages, while the firmware test world has 80 records and about 39 KiB stack headroom. The next design must budget return-store capacity and RAM before implementation. |
| M2 SLH-DSA | not started. |
| M3 `KECCAKF1600` | **device integration, executable model, reference agreement, and core Thumb projection done; ABI/dispatch instantiation open** — all three ML-DSA contracts use packed 200-byte `ShakeNative` states over 0x21 through the fail-closed Solar EVM-IR transform. Exact signer/verifier vectors pass; artifacts are 4,406 B signer, 4,152 B attempt, and 4,812 B verifier, with 5 s signer and 5 s verifier wall times and a 17.231 s full M4 suite. `EvmSpec` now has a draft-`HEGOTA` gate, 60 gas plus memory expansion, a pure 25-lane permutation, full 200-byte vectors, and step/writeback checks. The full Lean gate passes and applies the pinned patches reproducibly via `scripts/apply-evm-ref-patches.sh`. Memory-aware `EvmRef` agreement now covers success, underflow, and out-of-gas in the resident window with an explicit host-permutation hypothesis. The core Thumb projection now covers pop/fit/offset/expansion/host-writeback/status/DONE and composes with the reference post-state. Still open: handler-entry/dispatch and host-table ABI instantiation, host permutation correctness beyond vectors, and chain-gas measurement. See `docs/plans/lwe-m4-cost.md` and `crates/evm-ref/patches/README.md`. |
| M5–M8 | not started. |



| # | Question | Decision |
| --- | --- | --- |
| 1 | PIC meaning | **position-independent code** (not a programmable circuit) |
| 2 | mathlib in the spec | allowed in the `lwe-ref` proof package; `LeanModels` stays core-only |
| 3 | parameter set | **SLH-DSA-SHA2-128s** (the same set on device and chain) |
| 4 | message interface | **pre-hash only** — HashML-DSA and HashSLH-DSA, `M′ = 0x01 ‖ len(ctx) ‖ ctx ‖ OID(PH) ‖ PH(M)` |
| 5 | transport | **staged arena first, then return data** (add spillable return data after) |
| 6 | crate location | **`crates/lwe-core` here for now**, compartment-shaped so it can move |
| 7 | RNG | **deterministic** signing: ML-DSA `rnd = 0^32`; SLH-DSA `opt_rand = PK.seed` |
| 8 | `0x21` activation | **ship `KECCAKF1600` natively on the device** — no fork flag (too expensive for a custom non-chain EVM) |

## 0. What is being asked for

**The signer and the verifier live in EVM code** — checked Solidity / EVM
bytecode, the same program format the image already executes, so the same
contract that decides *what* to sign decides *how*: a `sign(bytes)` path, a
`verify(pk, m, sig)` path, and the policy around them are one artifact that the
proof tree treats like any other contract.

**The LWE core is a separate, integrated acceleration layer.** It JITs the
scheme-independent ring/vector operations into position-independent code (PIC)
that is loaded, paged and dispatched like bytecode (the `evm_next` stream is the
same shape). It exists so those operations are *faster*; it is not where the
scheme logic lives. It is shared, unchanged, with the MPC-via-FHE track.

Three consequences that the plan is built around:

1. **ML-DSA** is one lattice scheme instance: its signer and verifier are EVM
   code that calls the LWE core for the ring arithmetic (NTT, pointwise,
   rounding, sampling) and the EVM's own primitives for the rest.
2. **SLH-DSA** does not use the LWE core at all. It is "standard, via SHA-256",
   and its optimizations are EVM-side (midstate-reusing SHA-256 batching, WOTS+
   chain scheduling, FORS tree batching, signature layout) plus the hash
   primitive it rides on.
3. **The proposed `KECCAKF1600` opcode (EIP-8563)** is the single primitive both
   schemes' *hashing* wants: ML-DSA hashes with SHAKE128/256, and `KECCAK256`'s
   fixed 136-byte rate/pad10\*1/32-byte-output cannot compute any part of SHAKE.
   On the device it is **shipped natively** (decision 8: a fork flag costs more
   than it is worth in a custom non-chain EVM); a contract helper remains only
   as the chain-target fallback for chains where 0x21 is not enabled.

The proof obligation stays two-part: (i) the code is *correct* (implements the
FIPS specs, is memory-safe, does not leak secrets except as declared) and (ii)
the schemes' cryptographic security holds under standard assumptions (MLWE +
MSIS + SelfTargetMSIS for ML-DSA; only hash assumptions for SLH-DSA), tracked
with an explicit assumption ledger in the axiom gate.

**PIC** means position-independent code (decision 1): base-relative code with a
context pointer, loadable anywhere and paged like bytecode — the format in §3.

## 1. What binds today (measured from this tree)

Constants in `crates/evm-rt/src/limits.rs` and the paths that use them:

| Limit | Value | Effect on an EVM-resident signer/verifier |
| --- | --- | --- |
| `RET_BYTES` | 2048 (nested call: 1024) | `transact` returns at most 2048 B; a nested call's return is capped at 1024 (`RET_BYTES/2`, `machine.rs:681`). **ML-DSA-44's signature is 2420 B**, SLH-DSA-128s is 7856 B, so neither fits a *return*. |
| `MEM_BYTES` / `MEM_LIMIT` | 8192 resident / 65536 logical | 2048-byte native input (`copy_input`) and 8 KB resident memory are the two hard walls; a 7.8 KB signature is legal only in logical memory (page spill, `evm.mem.v1`) or as calldata. |
| `CODE_WINDOW` / `CODE_SLOTS` / `MAX_CODE` | 4096 / 6 / 24576 | A verifier that is ~16 KB of bytecode (the SLH-DSA 128s program is 16.5 KB; ML-DSA verifiers are ~24 KB) runs exactly as a paged contract does. |
| `NATIVE_SLOTS` | 8 | Ids 1 (add) and 2 (pipe) are taken. One new id is enough for the LWE core: **id 3**. |
| `stack` | 48K (`link/rp2040.x`, `crates/evm-fw/memory.x`) | A reference ML-DSA-44 signer peaks at **50.6 KB of stack** (PQClean reference C) — the LWE core's working set must be an arena, not stack. |
| heap | 64K `LlffHeap` | Enough for ML-DSA vectors if the core uses it or a static arena. |
| `NATIVE_SLOTS` / `MAX_LEAVES` / `MAX_CODE` | 8 / 16 / 24576 | `evm-build`'s pin libraries carry a guest image and leaf; a core image can ride the same mechanism. |

Existing machinery reused unchanged: **sentinel natives** (`FE 53 4E 54 ‖ id_be32`,
allowlisted, Merkle/custom gated; `NativeFn` returns `Ok(len) ≤ out.len()` or
`Err(())`), **pending/resume** (`ffi_*` → 1, `PendingIo`, `evm_resume`),
**code windows** (`page.rs`: `window_base`, `fill_window`; `CodeArena`),
**direct threading** (`evm_next` dispatches a 4-byte stream word; `thread.rs`
translates EVM bytecode; `is_sentinel` skips sentinels), **sealed storage**
(`storage::seal`/`open`, ChaCha20-Poly1305, prefixes `evm.slot.v1`/
`evm.mem.v1`/`evm.code.v1`), **build library** (`evm-build`: `{Name}Pin.sol` with
guest bytes, tag, keccak pin, irreducible, RAM bound; Solar compiles checked
Solidity), and the **proof tree** (`EvmRef`, `MpcRef` both on Lean
`v4.38.0-rc2`; `scripts/check-lean-proofs.sh` axiom gate; `lean-models` core).

Two facts about the current state that shape §4–§5:

- `op_sha3` calls **host keccak** (`ffi_keccak` → `keccak(data)`); there is no
  permutation opcode and no `KECCAKF1600` (`0x21` is `op_invalid`), but the
  `keccak` crate (0.1.6, via `sha3` 0.10) exposes `keccak::f1600` — the
  permutation — so the handler is a caller away, and the `sha3`/`keccak`
  dependency is already in `evm-rt`. Per decision 8 the device image enables
  `0x21` **unconditionally** (no fork flag); the fork-gated form exists only in
  the `EvmSpec` model and the chain-target path.
- **There is no RNG in the tree**, and none is needed: signing is
  **deterministic** (decision 7) — ML-DSA `rnd = 0^32` (FIPS 204 line 5) and
  SLH-DSA `opt_rand = PK.seed` (FIPS 205 Algorithm 22 line 2). No RNG
  prerequisite, no hardware driver workstream. Hedged signing stays a later
  opt-in once an RBG exists.

## 2. The two schemes, and what they cost

### ML-DSA (FIPS 204) — the LWE-core path

Ring `Z_q[X]/(X^256+1)`, `q = 8380417 = 2^23 − 2^13 + 1`, NTT degree 256.

| Set | (k, l) | η | τ | γ1 | γ2 | β | ω | pk | sk (exp) | sig | expected attempts |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| ML-DSA-44 | (4,4) | 2 | 39 | 2^17 | (q−1)/88 | 78 | 80 | 1312 | 2560 | 2420 | 4.25 |
| ML-DSA-65 | (6,5) | 4 | 49 | 2^19 | (q−1)/32 | 196 | 55 | 1952 | 4032 | 3309 | 5.10 |
| ML-DSA-87 | (8,7) | 2 | 60 | 2^19 | (q−1)/32 | 120 | 75 | 2592 | 4896 | 4627 | 3.85 |

Sign is Fiat–Shamir with aborts: `μ = H(tr ‖ M)`, `ρ'' = H(K ‖ rnd ‖ μ)`; loop:
`y = ExpandMask(ρ'', κ)`, `w = A·y` (NTT), `w1 = HighBits(w)`,
`c̃ = H(μ ‖ w1Encode(w1))`, `c = SampleInBall(c̃)`, `z = y + c·s1`,
`r0 = LowBits(w − c·s2)`; reject `‖z‖∞ ≥ γ1−β` or `‖r0‖∞ ≥ γ2−β`, retry
`κ += l`; `h = MakeHint(−c·t0, w − c·s2 + c·t0)`; reject `‖c·t0‖∞ ≥ γ2` or
`#ones(h) > ω`; output `σ = c̃ ‖ zEncode(z) ‖ hEncode(h)`. Verify:
`w′ = Â·ẑ − ĉ·t̂1` (NTT), `UseHint`, hash, compare. Hashes: **SHAKE128**
(ExpandA, ExpandMask) and **SHAKE256** (`H`) — both the Keccak-f[1600]
permutation; neither is `KECCAK256` (§4.3).

**Where the LWE core sits, and it is measured:** an EVM ML-DSA-44 verifier at
1.23 M gas (Fireblocks, 2026) puts ~37 % of the gas in SHAKE-256 (9 permutations
× 41.7k gas each in-contract), ~20 % in the 9 NTTs (45.7k / 54.4k each), and the
rest in packed decoding/memory. The same profile on a Cortex-M0+ reference C
signer (125 MHz, arXiv 2603.19340): sign **158.9 ms mean** (19.9 M cycles), p99
489 ms, max 1157 ms, keygen 39.8 ms, verify 44.0 ms, **peak stack 50.6 KB**
(65: 77.6; 87: 119.6), flash 8.4–8.9 KB + ~5 KB utility. On a Cortex-M4 (pqm4
`clean`): ML-DSA-44 sign 7.9 M cycles mean. So the targets are:

- On the **device** ("on-device" signing), the LWE core makes NTT + pointwise +
  rounding an order of magnitude cheaper than EVM-interpreted arithmetic, and
  the arena replaces the 50.6 KB stack. The core is the acceleration, EVM is
  the orchestration.
- On a **chain** (the EVM verifier), the core is the same acceleration layer,
  but the EVM-side cost is dominated by SHAKE (EIP-8563, §4.3) and the NTTs
  (EIP-7885 proposes precompiles at 220–340 gas per NTT; the Fireblocks
  implementation shows 45.7k/54.4k without precompiles).

### SLH-DSA (FIPS 205) — the "standard, via SHA-256" path

Hash-based; no lattice assumption. For **n = 16** (128s; 128f is the later
fallback) FIPS 205
§11.2.1 instantiates **everything with SHA-256**: `PRF`, `F`, `H`, `T_l` are
SHA-256 truncated to 16 bytes over the compressed 22-byte `ADRS` with the
`PK.seed ‖ toByte(0, 64−n)` first block shared; `PRF_msg =
Trunc16(HMAC-SHA-256(SK.prf, opt_rand ‖ M'))`; `H_msg = MGF1-SHA-256(R ‖ PK.seed
‖ SHA-256(R ‖ PK.seed ‖ PK.root ‖ M'), m)`. For **n ≥ 24** (192/256) `F`/`PRF`
stay SHA-256 but `H`, `T_l`, `H_msg`, `PRF_msg` switch to **SHA-512**.

| Set | n | h | d | h′ | a | k | lg w | m | pk | sk | sig |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| SLH-DSA-SHA2-128s | 16 | 63 | 7 | 9 | 12 | 14 | 4 | 30 | 32 | 64 | 7856 |
| SLH-DSA-SHA2-128f (later) | 16 | 66 | 22 | 3 | 6 | 33 | 4 | 34 | 32 | 64 | 17088 |

**Decision 3: the target set is SLH-DSA-SHA2-128s on both device and chain.**
Measured cost (pqm4 `clean`, Cortex-M4, 20 MHz): SHA2-128s sign **7.66 G**
cycles, verify 7.5 M. With the measured M0+ ≈ 2× M4 penalty that is **~120 s
per signature** at 125 MHz — the sign cost is accepted, and 128f (368.6 M
cycles, ~6–12 s, 17,088 B) stays a later option if the device flow needs it.
The 128s signature is 7,856 B; its calldata floor on a chain is 126,208 gas,
which is why 128s is also the chain set (EIP-8538 makes the same choice).

**SLH-DSA optimizations to adopt** (from the literature, measured there):

1. **SHA-256 midstate reuse.** The `PK.seed ‖ zero(64−n)` block is the same for
   every tweakable-hash call within a key. Hashing it once per key and
   continuing from that state is the single largest SLH-DSA sign win (about
   **2×** on a desktop: 470 → 249 ms; 62 → 33 ms keygen). It is also the
   *cheapest* optimization on the device: the state is 8 words and every
   `F`/`H`/`T_l`/`PRF` call starts from it.
2. **Root XMSS tree cache.** The top XMSS layer is key-fixed; caching its leaf
   hashes (8 KB for 128s) cuts sign hashes ~14 % (2.18 M → 1.89 M) at the cost
   of 8 KB of RAM. On the device that competes with the 264 KB SRAM; on a
   chain it is free (a key-committed storage slot) — but only if the cache
   format is part of the pinned key record.
3. **Batched SHA-256 over a WOTS+ chain / FORS tree.** WOTS+ chains are
   independent hashes over the same `PK.seed`-derived state; batching a chain's
   `w` steps into one call (and a FORS tree's leaves into one) is the EVM-side
   win that took a 128s verifier from 1.05 M to **0.52 M gas** (16.5 KB code,
   ~234 gas per chain step, i.e. 521 k at the mean of 1,870 steps), using the
   SHA-256 precompile at 0x02 for the *actual* compression and one call per
   chain, not one per hash. The same batching shape is what a `KECCAKF1600`
   contract call does in the SHAKE sets.
4. **SHA-512 is a separate story for n ≥ 24.** 192s costs 8.15 M gas in the
   above EVM verifier because SHA-512 has no precompile and is emulated (91 % of
   the gas). On the device, `sha2` 0.10 provides `Sha512` but it doubles the
   hash code; on a chain, SHA-512 is not in the plan until a precompile exists.
5. **SHA-256 only** (n = 16): no SHA-512 code, no 192/256 sets. SHA-512 costs
   8.15 M gas on-chain (91 % emulation, no precompile) and doubles the hash code
   on the device; it is not in this plan.

**Pre-hash only (decision 4).** The message is always `M′ = 0x01 ‖ len(ctx) ‖
ctx ‖ OID(PH) ‖ PH(M)` with `ctx = ""` by default, `PH` chosen from the FIPS
approved set, and the OID DER-encoded (11 bytes for every NIST CSOR hash/XOF;
FIPS 204 Algorithm 4 / FIPS 205 Algorithm 23). The digest `PH(M)` is computed
**before** the signer or verifier is entered — the image already has SHA-256
(precompile 0x02, `sha2`) and Keccak/SHAKE (0x21 from M3), so every approved
`PH` is available. Why pre-hash only: the signer then takes a fixed-size input
(≤ 64 bytes + 13 bytes of wrapper) instead of an unbounded message, which
removes the two-pass-over-`M` problem, removes the need for a streaming
`BEGIN/UPDATE/FINISH` ABI, and matches the size of the native input budget
(2048 B) by a wide margin. Pure SLH-DSA/ML-DSA is not implemented; a pure
signature produced elsewhere cannot be verified by this verifier and vice versa
(the 0x00/0x01 domain byte sees to that). The RFC 9881 / 9882 (ML-DSA in
X.509/CMS) and RFC 9909 (SLH-DSA in X.509) profiles cover the pure form;
this is a deliberate divergence recorded here — the OID in `M′` is what makes
the two families non-interchangeable. The 0x00-domain (pure) path can be added
later as one additional op if a profile requires it.

## 3. The pluggable LWE/RLWE/MLWE core (separate component)

New crate, **`crates/lwe-core`**, `no_std`, no deps outside core, no raw
pointers, no `extern` fn pointers — Hax-extractable like `evm-ref` and
`mpc-ref`. Compartment-shaped: its own `Cargo.toml` + `SPEC.md`, movable to
`mythdao-gh/lwe-core` with one `git mv` and pinned by both pico-evm and the
MPC/FHE track. **It is the acceleration layer, not the scheme**: EVM code owns
the FIPS algorithm; the core owns the ring algebra (§2).

### 3.1 What it holds

1. **`Params`** — one struct for all three families: `ring { degree n, modulus q,
   reduction (montgomery|barrett|rns), root ζ, bitrev }`, `shape { k, l }`
   (k=l=1 RLWE; degree=1 LWE), `bounds { η, τ, β, γ1, γ2, ω, d }`, and an FHE
   extension `glwe { rank, degree, ct_modulus, gadget }`.
2. **Closed op vocabulary** — each op is an entry point in a core image:
   modular (`reduce`, `norm`, `add_mod`, `sub_mod`, `mul_mod`, `montgomery`,
   `barrett`), ring (`ntt`, `intt`, `pointwise`, `pointwise_acc`), sampling
   (`sample_uniform`, `sample_cbd`, `rejsample`, `sampleinball`), vector/matrix
   (`matvec`, `dot`, `lin_comb`), rounding (`power2round`, `decompose`,
   `highbits`, `lowbits`, `makehint`, `usehint`), packing (`pack_*`, `unpack_*`),
   and FHE-only ops (`mod_switch`, `key_switch`, `gadget_decompose`,
   `automorphism`, `external_product`, `blind_rotate`) declared now so the
   format never changes.
3. **Core image format** (the PIC artifact):

   ```text
   header (64 B):
     0   "LWE1"                   magic
     4   version u16, arch u16    arch: 0 thumb1-pic, 1 rv32im, 2 evm, 3 host
     8   param_hash [32]          keccak of the canonical Params encoding
     40  code_len u32, entry_count u32
     48  entry_table_off u16, pool_off u16, scratch_bytes u16, stack_bytes u16
   code[]              position-independent bytes, offsets relative to base
   entry_table[]       { op u16, flags u16, off u32 }   // off is base-relative
   pool[]              twiddle tables, Barrett μ, parameter block (base-relative)
   ```

   Position independence on thumbv6m: no absolute address; every branch is a
   relative `bl`/`b`; literal pools are offsets; all data through a context
   pointer with base/length buffer pairs. One image loads at any base (RAM,
   flash, paged window) without relocation.
4. **Generation** — `gen : Params → CoreImage`, host-side at build time (pinned
   by `merkle::leaf_hash` like a contract leaf), later on-device. It expands
   parameterised templates (degree, modulus, twiddle tables, unroll depth), not
   arbitrary code. Backends: `arch 0` thumb1-pic (the device), `arch 1` RV32IM
   (for `mpc-ref`'s guest), `arch 2` EVM (for a chain-side verifier — this is
   where "one parameter set compiles to every target" lands, the
   cross-language-sharing thesis of `docs/plans/central-models-repo.md`),
   `arch 3` host (reference, for tests and extraction).
5. **Loading and storage** — `evm.core.v1` sealed prefix, or embedded in the pin
   library like a guest (`evm-build`), paged through `page.rs` (`CoreArena` /
   the existing `CodeArena`). Keccak of the image is a firmware-root leaf or a
   pin constant: only a pinned image dispatches. This is the same rule as a
   sentinel.
6. **Dispatch** — entry table lookup by op id, then `bx` to `base + off`,
   mirroring `evm_next`'s stream dispatch with a base added (the natural
   implementation is a 4-byte `{base, off}` pair; base is a constant in the
   loaded image). A scheme is a **manifest** (`id`, `params`, `image_hash`,
   entry map, and a short **pipeline** calling entries with argument
   descriptors). A new lattice scheme is a manifest plus, at most, one new core
   entry — not new firmware.
7. **Why the MPC/FHE track shares it** — `docs/plans/state-machine-and-mpc.md`
   §§3–4's guest is RV32IM under XOR shares; an FHE bootstrap is a committed
   guest. The same `Params`/op vocabulary/`arch 1` backend gives that guest
   ring arithmetic it has none of today (TFHE blind rotation, BGV/BFV
   mod-switch, gadget decomposition). The share is the *spec and generator*: the
   signature path instantiates ML-DSA and runs `arch 0` (or `arch 2`), the FHE
   path instantiates the FHE parameter set and runs `arch 1`. One proof
   obligation, two consumers.

## 4. The EVM program: signer and verifier

### 4.1 Program split (the part the user asked to move)

**Everything the FIPS specs define is EVM code.** That means:

- `signer.sol` / `signer.evm`: the ML-DSA sign algorithm (seed expand, `μ`,
  rejection loop, `z`, `r0`, `h`, packing) and the SLH-DSA sign algorithm
  (`H_msg`, FORS, WOTS+, XMSS hypertree, packing) are EVM bytecode, built by
  `evm-build` with Solar from checked Solidity, no `assembly` block (the same
  rule as `contracts/Protocol.sol`).
- `verifier.sol` / `verifier.evm`: `HashML-DSA.Verify` and `HashSLH-DSA.Verify`
  — input `pk ‖ sig ‖ M′`, `M′ = 0x01 ‖ len(ctx) ‖ ctx ‖ OID(PH) ‖ PH(M)` is at
  most 77 bytes (decision 4: pre-hash only), parsed without length prefixes in
  the EIP-8355 / EIP-8538 shape; return one 32-byte word, never revert on a bad
  signature, charge up front. Signing is deterministic (decision 7), so a
  verifier cannot tell hedged from deterministic and this subset verifies only
  pre-hash-family signatures (the domain byte and OID encode that).
- Both call the LWE core (id 3) for the expensive ring ops (§4.2) and the hash
  primitives of §4.3 for hashing; nothing in the FIPS logic moves off-EVM.

**The LWE core is an integrated accelerator**, addressed as a native sentinel
(§4.2) or, on a chain, as a precompile row. The same core image is what a
device-side `signer` runs. "On-device" and "on-chain" are the same two
artifacts under two execution environments.

### 4.2 The LWE-core ABI (native id 3, `FE 53 4E 54 00 00 00 03`)

A native call carries at most 2048 bytes of input (`copy_input`) and returns at
most 2048 (`RET_BYTES`, 1024 when nested), so the argument block is five 32-byte
words `[op, handle_a, handle_b, out_handle, flags]`, where a *handle* is a
32-byte key into the signer/verifier arena (`lwe.scratch.v1` sealed, or a static
`LWE_ARENA`), and `op` is the manifest entry id. The core writes its result at
the out handle; the EVM side reads it with a `READ` word (`[READ, handle,
word_index]`).

**Transport is staged first, then return data (decision 5).** Stage 1 ships the
staged arena + word `READ` transport: it needs no interpreter change, and it is
the only option for a `w = A·y` result for k=4 (4 KB) or a 7,856-byte signature.
Stage 2 adds **spillable return data**: the `RET_BYTES` cap grows through the
existing page mechanism (`evm.ret.v1`, like `evm.mem.v1`/`evm.code.v1`), so a
contract's `RETURN` can carry a full signature and a caller reads it with
`RETURNDATACOPY`/`RETURNDATASIZE` rather than N `READ` calls. Stage 2 is a
separate change after M1, not a prerequisite; the arena remains the working
buffer either way.

| op | entry | args | notes |
| --- | --- | --- | --- |
| 0 `PARAMS` | — | `param_hash` | select/validate the loaded core image against the manifest |
| 1 `NTT` / 2 `INTT` | `ntt`,`intt` | in/out poly handles | 256-coeff; degree from params |
| 3 `POINTWISE` / 4 `POINTWISE_ACC` | `pointwise`,`pointwise_acc` | two in, one out | matvec row accumulation |
| 5 `REDUCE` / 6 `MULMOD` | `reduce`,`mul_mod` | — | lane-local Barrett, §4.4 |
| 7 `PACK` / 8 `UNPACK` | `pack_*`,`unpack_*` | — | bit-pack `t1`/`z`/`w1` |
| 9 `SAMPLE` | `rejsample`/`sampleinball` | — | SHAKE output in, poly out |
| 10 `ROUND` | `highbits`/`lowbits`/`usehint`/`makehint` | — | the ML-DSA rounding family |
| 11 `MATVEC` | `matvec` | A handle, y handle, out | fused `Â·ẑ − ĉ·t̂1` (the largest verifier op) |

Entry ids are the manifest's; the header's `entry_table` is the source of truth.
A caller that needs an op the image does not have gets `Err(())` (a revert at
that call) rather than a wrong answer.

### 4.3 Hashing: the proposed `KECCAKF1600` opcode (EIP-8563)

**Device status (2026-12-31):** `ShakeNative` stores the sponge as 200
little-endian bytes and calls 0x21 through the checked `evm-build` IR transform.
The previous `Shake` library is retained unchanged for chain targets. Exact
ML-DSA sign/verify vectors, default, M4-only, and combined QEMU suites pass.
The executable `EvmSpec` model and vectors also pass through the Lean axiom
gate. Preparing the agreement proof exposed and fixed a shared firmware bug:
`evm_mexpand` now rounds the logical end up to 32 bytes with overflow checks.
QEMU regressions cover `MSIZE` after a one-byte write and `KECCAKF1600` at
offset 1; default, M4-only, and combined suites pass. Memory-aware `EvmRef`
agreement and the core Thumb handler projection are proved for success and the
failure routes; handler-entry/dispatch and host-table ABI instantiation remain open.

Both schemes hash through Keccak-f[1600], and neither can use `KECCAK256`:

- **ML-DSA** needs **SHAKE128** (ExpandA, ExpandMask) and **SHAKE256** (`H`):
  domains differ (`0x1F`, not `0x01`), rates differ (168 for SHAKE128, 136 for
  SHAKE256), and the squeezed output is 64 bytes (`μ`) or a multi-block chain
  whose intermediate 1600-bit states `KECCAK256` never exposes. An EVM
  ML-DSA-44 verifier spends **~37 % of its gas** (about 3.0 M) on SHAKE, and
  every in-contract permutation costs ~41.7 k gas even after the best published
  optimisation (153 k → 41.7 k). There is no shortcut through `KECCAK256`.
- **SLH-DSA-SHAKE** sets would have the same problem (§2), which is why EIP-8538
  chose the SHA2 sets for the precompile — and why `KECCAKF1600` is the
  primitive that makes the SHAKE sets viable on-chain too.

**EIP-8563** (Vitalik Buterin, Kevaundray Wedderburn; draft, 2026-12-17; 0x21
sits unassigned after `KECCAK256` at 0x20; PFI for the Hegota fork, the only
cryptographic opcode still under consideration):

- pops one `offset`; applies `KECCAK-p[1600,24]` in place to
  `memory[offset:offset+200]` as 25 **little-endian** 64-bit lanes;
- gas `60 + memory_expansion`; permitted under `STATICCALL`; expands memory to
  `ceil((offset+200)/32)*32` and zero-extends; arbitrary byte offsets allowed;
- no output on the stack; the 200-byte state is in memory.

**Plan for it, and for its absence:**

1. **Implement `0x21` in this image, natively and unconditionally** (decision
   8: a custom non-chain EVM has no consensus fork schedule to hide it behind,
   and a fork flag costs more than it is worth). A `KECCAKF1600` handler in
   `evm.S` (pop offset, `evm_mexpand` 200 bytes, `blx` to a host `ffi_f1600`
   that calls `keccak::f1600` in place on the 200-byte memory window, DONE)
   plus `op_invalid` removed from the 0x21 slot — no gate, no enable flag.
   `evm-rt` already has the `keccak` crate (0.1.6, a `sha3` 0.10 dependency)
   whose `pub fn f1600(state: &mut [u64; 25])` is the permutation `sha3` uses,
   so `ffi_f1600` is a call away (the 200-byte buffer is 25 little-endian
   lanes, the same layout the EIP specifies); the test vectors are EIP-8563's
   (all-zero state, empty SHA3-256 block, and the equivalence with `KECCAK256`
   at lengths 0/135/136/300).
2. **The evm-ref / guillotine-mini model needs the same opcode** for the
   agreement theorems: `EvmSpec.step` at 0x21, a `wordOp`-style handler that
   reads the 200-byte memory window, permutes 25 lanes and writes back.
   `unsupportedOpcode` in the model lists 0x21 today only as unknown; adding
   it as a real opcode *with* the EIP's fork gate in the model is the model
   change (the model is fork-aware; the firmware is not), and the `EvmRef`
   bridge theorem follows the existing `wordOpAvailable`/`precompile`
   templates.
3. **Use it from the EVM programs**: the ML-DSA verifier/signer does SHAKE128/256
   via `KECCAKF1600` (sponge in memory; absorb/squeeze in 64-bit lanes; the
   `0x1F` domain byte and the rate are caller-side, as the EIP says). The
   expected effect: SHAKE drops from ~3.0 M gas to 9 × (60 + expansion) ≈ 9 ×
   100 gas of permutation gas plus memory traffic, i.e. the 0.38 M SHAKE budget
   of the best contract implementation collapses to a few thousand gas — the
   `KECCAKF1600` research at ethpq measured a **50 % cut** of the whole
   permutation cost (`20,622 gas` vs `40,948` pinned reference) and the Fireblocks
   verifier's SHAKE bucket was 37 % of 1.23 M, so a ~0.4–0.5 M saving per
   ML-DSA-44 verify is the target.
4. **Fallback path for chains without 0x21** (chain-target programs only): a
   contract `f1600` helper (~21.6 KB runtime, ~41.6 k gas/perm at best) callable
   via `staticcall`; the program checks `EXTCODESIZE` of the helper and refuses
   if absent — the same fail-closed discipline the EIP-8538 verifiers use for the
   SHA-256 precompile. The device image uses `0x21` unconditionally (it is ours,
   pinned by the root), so the fallback is chain-only, and the device image
   carries no fork gate.
5. **Pricing note**: the 60-gas price is provisional and its interaction with
   `KECCAK256`'s 6 gas/word is a live debate (a `17W/4` coupling invariant;
   ZK-EVM provers). Our program should not depend on the number; the cost model
   in §6 takes the per-permutation price as a parameter.

### 4.4 SLH-DSA-side EVM work (it does not use the LWE core)

- **SHA-256 through the precompile 0x02** for the actual compressions, with the
  **chain-step batching** that took SLH-DSA-128s verification to ~0.52 M gas:
  one precompile call per WOTS+ chain step and per FORS node rather than per
  hash, the `PK.seed` block hashed once into a midstate carried across calls,
  and the signature's bit-packed format decoded once. (This is an EVM-side
  change only; it has nothing to do with the LWE core.)
- **Signature-size economics**: the 7,856-byte 128s signature is 126,208 gas of
  calldata floor (untouchable by any verifier cleverness); the EIP-8538 draft
  argues the 128s sets for chain verification specifically for that reason.
- **FORS/WOTS layout**: batch the `k = 14` FORS trees and the `len = 67` WOTS+
  chains into the minimum number of precompile calls; cache the `PK.seed`
  midstate in memory for the whole verify (one 8-word value).
- **Device side**: the same code structure but the compression is
  `sha2::Sha256` in the host (or the RP2350 SHA-256 block on a different
  target); the midstate caching (2×) and root-XMSS cache (~14 %) from §2 do the
  work. With pre-hash only (decision 4) the signer input is a fixed ≤ 77-byte
  `M′` in `SIGN_ARENA` — there is no message pass at all and no streaming
  `BEGIN/UPDATE/FINISH`; the only unbounded thing is the signature, which is
  staged and read word-wise (decision 5).

### 4.5 EVM side: who holds keys and what is pinned

A 32-byte **seed** is the only stored secret (ML-DSA: expand `s1,s2,t0`; SLH-DSA:
64-byte `SK.seed ‖ SK.prf` in two 32-byte records), under the existing device-key
sealing (`storage::seal`, prefix `evm.sign.v1`), never crossing the pipe in the
clear. `evm-build`'s `Pin` grows `{ core_image, core_pin, scheme }` so
`{Name}Pin.sol` carries the core image hash and parameter block the way it
carries a guest and its keccak pin today; the driver does not hardcode a
parameter set. The firmware root pins the core image leaf, so a changed core
image is a re-flash of the root, not a silent upgrade. The signer/verifier
programs themselves are ordinary contract leaves in the same root (or the
existing `fixtures::all` table).

## 5. Milestones

Ordered so each ends in a checkable artifact; M1 signs and verifies end to end
without touching the JIT.

| # | Deliverable | Gate |
| --- | --- | --- |
| M0 | `crates/lwe-core` scaffold: `Params`, op enum, host reference for `ntt`/`intt`/`pointwise`/`reduce`, `SPEC.md`, `gen` producing a host image; FIPS 204/205 test vectors | `cargo test -p lwe-core`; vectors match |
| M1 | **EVM signer + verifier** for HashML-DSA-44, deterministic (checked Solidity via `evm-build`/Solar, no assembly): `M′ = 0x01 ‖ 0x00 ‖ OID(PH) ‖ PH(M)` pre-hash only, `rnd = 0^32`, sign seeded from sealed 32-byte key, `pk‖sig‖M′` parse, result staged in the arena + word `READ`; on QEMU and host test | QEMU suite prints the signature; independent host verifier accepts; NIST/ACVP KATs for HashML-DSA-44 and the deterministic vector pass |
| M1b | **Stage 2 transport**: spillable return data (`evm.ret.v1`, page-backed `RET_BYTES`) so `RETURN` carries a full 7,856-byte signature and callers read with `RETURNDATACOPY`/`RETURNDATASIZE`; the arena/`READ` path stays | a signature-length return round-trips; `RET_BYTES` page tests; no interpreter change beyond the cap |
| M2 | **EVM verifier + signer for HashSLH-DSA-SHA2-128s** (SHA-256 via precompile 0x02, midstate reuse, chain-step batching, FORS/WOTS batching, deterministic `opt_rand = PK.seed`) | KATs (HashSLH-DSA-SHA2-128s); gas and cycle numbers recorded vs 0.52 M (chain) and 7.66 G cycles (device); the ~120 s device sign cost accepted per decision 3 |
| M3 | **`KECCAKF1600` (0x21)**: handler in `evm.S`, `ffi_f1600` via `keccak::f1600`, **native/unconditional** on the device (decision 8, no fork flag), EIP-8563 vectors; model in `EvmSpec` (with its fork gate) + agreement theorem in `EvmRef`; ML-DSA verifier/signer switch SHAKE128/256 onto it; chain-target fallback helper kept | vector tests; gate green; ML-DSA verify gas measured before/after (target ~0.4–0.5 M saved) |
| M4 | **LWE core `arch 0`** (thumb1-pic) for the ML-DSA core ops; `CoreArena` + paging; EVM ML-DSA program calls id 3 for `NTT`/`POINTWISE`/`MATVEC`/`ROUND`; differential vs M1 | same signatures/verify results; cycle + RAM vs 19.9 M cycles / 50.6 KB |
| M5 | **Lean**: spec (`LeanModels.Semantics.Crypto.LWE`, `…Signature`), Hax extraction of `lwe-core` (`LweRef`), generator translation validation (PIC, memory safety, secret-independence), scheme functional correctness (`verify(pk,m,sign(sk,m))`) for ML-DSA and SLH-DSA, and the `KECCAKF1600` semantic theorem | `check-lean-proofs.sh` grows a third package; no `sorry` in the gated set |
| M6 | **Crypto security ledger**: ML-DSA EUF-CMA from MLWE+MSIS+SelfTargetMSIS (ROM) and SLH-DSA (hash assumptions) as `Reduction`/`SecureExceptFor` statements with an explicit `assumed` list | gated theorems; assumption list reviewed |
| M7 | **`arch 1`** RV32IM backend + FHE ops in `Params`, exercised by `mpc-ref` (blind-rotation or mod-switch under ideal triples) | `mpc-ref` test + gated theorem |
| M8 | Optional: `arch 2` EVM backend for the on-chain verifier; RP2350 SHA-256 backend; SHAKE-parameter SLH-DSA via 0x21 | not on the critical path |

## 6. Lean proof plan: what "secure (generates secure code)" means

The same three claims as the previous revision, now with the split of §4:

1. **Specification** in `lean-models`: ring `Z_q[X]/(X^n+1)` as a concrete
   polynomial over `Fin q`, NTT/INTT, sampling, rounding, packing; ML-DSA and
   SLH-DSA as functions on bytes; `f1600` as a function `25 → 25` lanes plus the
   sponge (rate, padding, squeeze). Decision 2: `LeanModels` stays core-only, and
   the `lwe-ref` *proof package* takes mathlib for the NTT algebra (it sits
   beside `evm-ref`, which already has mathlib via aeneas).
2. **Code correctness** — two surfaces:
   - the **EVM programs** (signer/verifier) via `evm-ref`/guillotine-mini
     execution: for each program, `step` agreement against the model, which
     needs `0x21` in the model (M3) and the precompile `0x02` behaviour already
     modelled;
   - the **LWE core** via **translation validation**: `gen : Params → CoreImage`
     is a Lean total function mirrored by extracted Rust; the checker proves
     (a) functional `eval (gen p) op = spec p op` per op in the pipeline,
     (b) structural PIC constraints (no absolute address, branch/pool offsets
     base-relative, in range), (c) memory safety (every load/store inside a
     declared buffer), (d) secret-independence (no branch/index on secret data
     except the declared rejection loops, which leak only the attempt count —
     the property the RP2040 paper measured). Signing is deterministic
     (decision 7), so that count is a function of the message and key only; it
     is still the declared exception, not a free variable). The Rust generator
     is untrusted; the Lean checker is the trusted small part.
3. **Cryptographic security** in `LeanModels.Contract` (`Reduction` with named
   `assumed` deps, `RandomOracle` for hash gaps, `SecureExceptFor`): ML-DSA
   EUF-CMA from MLWE ∧ MSIS ∧ SelfTargetMSIS in (Q)ROM; SLH-DSA from hash
   assumptions only. The deep reductions are research-scale (precedent: Barbosa
   et al.'s EasyCrypt Dilithium proof), so M6 delivers the statement, the
   dependency structure and the ledger; the reduction itself is tracked as an
   explicit assumption in the gate, never silently claimed.

**Gas as a first-class metric** (consistent with the org's auto-merge metric
work, `lean-models/Automation/Metrics.lean`): the EVM verifier's gas is a
function of the signature and the precompile prices, so the "optimize a metric"
gate can accept a change that lowers the proven gas bound without changing a
theorem statement — the `gas`/`cycles` cost classes in `Metrics.lean` are the
right shape, and the cost model in §4.3 (60 gas per `KECCAKF1600`, 6 gas/word
for `KECCAK256`, the SHA-256 precompile's 60 + 12/word) is a parameter, not a
constant in a theorem.

## 7. The trust base this adds

Above the eight in `docs/plans/lean-proof-stack.md` §5: the `lwe-core` generator
+ PIC semantics (bounded by translation validation, M5); the `KECCAKF1600`
opcode's semantics and gas (new consensus-adjacent surface — the model in
`EvmSpec` is the assurance, and gas is provisional); the SHAKE/HMAC/MGF1/SHA-256
instances (the Keccak permutation is already the image's for `keccak`; SHA-256
is already in `sha2` for precompile 2 — now it runs over secrets, so the
README's "not a side-channel-resistant signer" sentence must be revisited:
`sha2`'s soft backend makes no constant-time claim); the pre-hash `PH`/OID
instances of decision 4 (the approved set, encoded in `M′`); and the
MLWE/MSIS/SelfTargetMSIS assumptions (M6). No device RNG is in the trust base:
signing is deterministic (decision 7).

## 8. Decisions (resolved 2026-12-31)

All eight questions from the review draft are settled (see the table at the top
of this document); they are kept here as a decision record, not as open items.

- **Q1 — PIC means position-independent code.** Base-relative code with a
  context pointer, loadable anywhere, paged like bytecode; not a programmable
  integrated circuit. §3's format stands.
- **Q2 — mathlib in the spec.** `LeanModels` stays core-only; the `lwe-ref`
  proof package may depend on mathlib for the NTT algebra (it sits beside
  `evm-ref`, which has mathlib via aeneas).
- **Q3 — parameter set is SLH-DSA-SHA2-128s** on both device and chain. The
  ~120 s device signing cost at 125 MHz is accepted; 128f stays a later option.
- **Q4 — pre-hash only.** `M′ = 0x01 ‖ len(ctx) ‖ ctx ‖ OID(PH) ‖ PH(M)` for
  both schemes (HashML-DSA, HashSLH-DSA); the digest is computed by the caller
  before entering the signer/verifier. No streaming pure path; the 0x00-domain
  pure form can be added later as one op.
- **Q5 — staged first, then return data.** Stage 1: arena + word `READ` (no
  interpreter change); Stage 2: spillable return data through `evm.ret.v1` so
  `RETURN` can carry the full signature and a caller reads with
  `RETURNDATACOPY`/`RETURNDATASIZE`. Stage 1 ships in M1; Stage 2 is a separate
  follow-up, not a prerequisite.
- **Q6 — the crate lives here for now.** `crates/lwe-core` in this workspace
  with a `SPEC.md`, compartment-shaped so it can move with one `git mv` when
  the MPC/FHE side wants to pin it from its own repo.
- **Q7 — deterministic signing.** ML-DSA `rnd = 0^32` (FIPS 204 line 5),
  SLH-DSA `opt_rand = PK.seed` (FIPS 205 Algorithm 22 line 2); no RNG, no
  hardware driver, and hedging stays an opt-in once an RBG exists.
- **Q8 — `0x21` ships natively and unconditionally on the device.** No fork
  flag (a fork schedule is a consensus-chain concern and is too expensive for a
  custom non-chain EVM). The fork-gated form lives only in the `EvmSpec` model
  and the chain-target programs; the device image has the opcode always on.

## 9. Out of scope

A native ML-DSA or SLH-DSA **precompile** (the EIP drafts defaulted to DFI;
this plan keeps the verifier as EVM code + the core opcode, which is the
difference between "the EVM verifies it" and "a precompile verifies it");
`EIP-7885` NTT precompiles as a dependency (mentioned as comparison; the LWE
core is our own acceleration layer); the MPC/FHE implementation beyond exercising
the shared core (M7); the RNG hardware driver (deterministic signing, decision
7); hedged signing; pure (0x00-domain) signatures; 128f/192/256/SHAKE SLH-DSA
sets; the RP2350 SHA-256 backend; an on-chain `arch 2` core before M8.

## Sources

- FIPS 204 (ML-DSA) parameter table, algorithms, SHAKE128/256 instantiation:
  <https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf>
- FIPS 205 (SLH-DSA) parameter table, §11.1/§11.2 hash instantiations (SHA2 128
  sets are SHA-256 throughout; 192/256 switch `H`/`T_l`/`H_msg`/`PRF_msg` to
  SHA-512): <https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf>
- ML-DSA / SLH-DSA sizes and OIDs: <https://hadamard.com/post-quantum-tracker/>
- Cortex-M0+ / RP2040 ML-DSA benchmarks (PQClean reference C, 125 MHz, sign
  latency and variance, peak stack, flash), arXiv 2603.19340v6:
  <https://arxiv.org/html/2603.19340v6>
- pqm4 Cortex-M4 cycle/stack tables (`benchmarks.csv`): <https://github.com/mupq/pqm4>
- **EIP-8563 `KECCAKF1600` (0x21)**: abstract, spec (offset, 200-byte in-place
  permutation, little-endian lanes, 60 + memory expansion gas, STATICCALL,
  vectors): <https://eip.tools/eip/8563>; discussion and pricing:
  <https://ethresear.ch/t/pricing-eip-8563-keccakf1600-for-zk-evms-and-hegota-shake256-320-the-17w-4-coupling-invariant/26474>;
  client PRs Nethermind #17054, Besu #12328; EIPs PR
  <https://github.com/ethereum/EIPs/pull/12961>
- **EIP-8355 ML-DSA precompiles** (0x12–0x14, input shape, gas):
  <https://eips.ethereum.org/EIPS/eip-8355>
- **EIP-8538 SLH-DSA precompiles** (0x14–0x16, SHA2 128s/192s/256s, gas 230k/
  490k/710k + 6/word, 3825-compression ceiling):
  <https://eips.ethereum.org/EIPS/eip-8538>
- **EIP-7885 NTT precompiles** (NTT_FW/INV 220–340 gas, VECMULMOD 0.32/elem;
  Dilithium/Falcon/Kyber): <https://eips.ethereum.org/EIPS/eip-7885>
- **Fireblocks EVM ML-DSA-44 verifier**: 1.226 M gas vs 8.095 M baseline;
  per-component gas (Keccak-f[1600] 41.7k, NTT 45.7k/54.4k), packed SWAR, lazy
  Barrett: <https://github.com/fireblocks-labs/evm-ml-dsa-verifier/blob/main/docs/EXPLAINER.md>
- **EVM SLH-DSA-128s verifier** (0.52 M gas, 16.5 KB code, ~234 gas/chain step,
  SHA-256 precompile batching, `PK.seed` midstate):
  <https://github.com/ethereum/evm-pq-verifiers/blob/main/src/slhdsa/README.md>
- **SLH-DSA optimizations** (midstate caching 2×, root XMSS tree cache ~14 %,
  AVX2/SHA-NI, gas and cycle tables): <https://conduition.io/code/fast-slh-dsa>
  and <https://github.com/conduition/slh-experiments>
- **Pre-hash encoding** (`M′ = 0x01 ‖ len(ctx) ‖ ctx ‖ OID(PH) ‖ PH(M)`), FIPS
  204 §5.4 Algorithm 4–5 / FIPS 205 §10.2 Algorithm 23; approved `PH` set and
  DER OIDs (11 bytes for NIST CSOR hashes/XOFs):
  <https://docs.rs/krypteia-quantica/latest/quantica/prehash/index.html>
- **Deterministic signing**: FIPS 204 line 5 `rnd = 0^32` (default is hedged);
  FIPS 205 Algorithm 22 line 2 `opt_rand = PK.seed` for the deterministic
  variant: <https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf>
- **`keccak::f1600`** (the permutation, `keccak` 0.1.6, a `sha3` 0.10
  dependency): <https://docs.rs/keccak/0.1.6/keccak/fn.f1600.html>
- Compact Dilithium for M0+-class memory (<7 KB signing stack), Bos, Renes,
  Sprenkels, AFRICACRYPT 2022 (cited in arXiv 2603.19340).
- Dilithium security proof mechanisation: Barbosa et al., CRYPTO 2023
  (EasyCrypt), DOI 10.1007/978-3-031-38554-4_12.
- In-repo: `crates/evm-rt/src/{limits,machine,page,storage,thread,precompiles,keccak}.rs`,
  `crates/evm-fw/asm/evm.S`, `crates/evm-build/src/lib.rs`, `crates/mpc-ref`,
  `docs/plans/{state-machine-and-mpc,lean-proof-stack,central-models-repo}.md`,
  `docs/sketches/cryptography.md`.
