# M4 PIC core implementation plan

Date: 2026-12-31
Branch: `feat/lwe-m4`
Prototype: `lwe-device-prototype-44a55fd`

**Verdict:** build a separate PIC path and keep the Rust prototype as the oracle. The first proof is one NTT entry running at two RAM addresses. Full M4 is complete only when paged dispatch and an EVM-resident ML-DSA program match the prototype.

## 1. Requirements

- **R-1 Preserve the prototype** — user request, 2026-12-31.
- **R-2 Generate thumb1 PIC images** — `lwe-jit-signing.md` §3 and M4.
- **R-3 Load, pin, page, and dispatch images** — `lwe-jit-signing.md` §3 and M4.
- **R-4 Run the ML-DSA ring ops with bounded RAM** — `lwe-jit-signing.md` M4.
- **R-5 Expose generic core calls through native id 3** — `lwe-jit-signing.md` §4.2.
- **R-6 Match the prototype and measure cost** — user request and `lwe-jit-signing.md` M4.
- **R-7 Call the core from EVM-resident ML-DSA code** — `lwe-jit-signing.md` §4 and M4.

## 2. Approach

### R-1 Preserve the prototype

- **Approach:** keep a Git tag, branch, ELF, disassembly, and QEMU log. Keep the Rust entry points as test oracles.
- **Touches:** prototype archive and differential tests.
- **Test seam:** the saved prototype ELF and the existing host reference tests.
- **Acceptance:** [ ] the tag rebuilds the saved artifact　[ ] prototype sign/verify still passes　[ ] M4 tests can call the oracle.
- **Hard part:** running both large workspaces together exceeds the heap; tests must initialize and destroy them sequentially.

### R-2 Generate thumb1 PIC images

- **Approach:** assemble leaf entries with local branches and constant pools. Pass every mutable buffer and shared table through a context pointer. Reject relocations.
- **Touches:** the host-only generator and image format.
- **Test seam:** generated image bytes and object relocations.
- **Acceptance:** [ ] entries have offsets and lengths　[ ] no absolute relocations remain　[ ] identical bytes run at two bases.
- **Hard part:** accidental absolute literal pools or cross-entry calls.

### R-3 Load, pin, page, and dispatch images

- **Approach:** validate the header and pin, copy an entry window into executable RAM, then call its Thumb address. Keep shared pools in a separate resident window.
- **Touches:** CoreArena and native dispatch.
- **Test seam:** CoreArena dispatch with resident and nonresident entries.
- **Acceptance:** [ ] bad pins and malformed entries fail　[ ] paged entries run　[ ] out-of-window calls fail.
- **Hard part:** an entry or literal pool crossing a window boundary.

### R-4 Run the ML-DSA ring ops with bounded RAM

- **Approach:** specialize leaf entries from `Params`. Start with NTT, then add inverse NTT, pointwise, matrix-vector, and rounding entries.
- **Touches:** generated ring entries and CoreArena buffers.
- **Test seam:** each native core op against `lwe-core`.
- **Acceptance:** [ ] NTT/INTT vectors match　[ ] pointwise and MATVEC match　[ ] rounding matches　[ ] RAM stays within the heap budget.
- **Hard part:** signed overflow and Montgomery reduction must match bit for bit.

### R-5 Expose generic core calls through native id 3

- **Approach:** use op and arena handles in a fixed request header. Add bounded LOAD and READ chunks; keep secret buffers write-only when required.
- **Touches:** native id 3 and the staged arena.
- **Test seam:** sentinel transactions, not direct Rust calls.
- **Acceptance:** [ ] valid calls succeed　[ ] bad handles and ops revert　[ ] chunked reads round-trip　[ ] secret reads follow policy.
- **Hard part:** confusing prototype op ids with manifest entry ids.

### R-6 Match the prototype and measure cost

- **Approach:** run identical inputs through Rust and PIC entries. Record output equality, image size, RAM high-water estimates, and available cycle counters.
- **Touches:** differential suite and measurement log.
- **Test seam:** host tests plus QEMU.
- **Acceptance:** [x] all vectors match　[x] prototype full-sign cross-check passes sequentially　[x] size and RAM are recorded.
- **Hard part:** QEMU cycle counts are not hardware cycle counts.

### R-7 Call the core from EVM-resident ML-DSA code

- **Approach:** connect the M1 signer/verifier to manifest entries. Use a small EVM driver first, then the full program when M1 lands.
- **Touches:** EVM contracts and pin libraries.
- **Test seam:** EVM bytecode transactions on QEMU.
- **Acceptance:** [x] an EVM driver calls NTT and reads the result　[x] the M1 program matches the prototype　[x] unsupported entries revert.
- **Hard part:** M1 is not implemented, so full M4 cannot be claimed before that dependency lands.

## 3. Phases

### Phase 1 — One PIC entry executes at two addresses

**Covers:** R-1 Preserve the prototype and R-2 Generate thumb1 PIC images.

**Goal:** a generated NTT entry matches the Rust vector after relocation.

**Tasks**

- Archive the prototype ELF and disassembly
- Add the host generator and strict image validation
- Emit the first NTT leaf entry and its pool
- Execute one image at two RAM bases
- Compare both results with the Rust NTT vector

**Proof:** both executions match and the object has no absolute relocations.
**Not here:** other ops, EVM calls, and production key handling.

### Phase 2 — CoreArena pages and dispatches entries

**Covers:** R-3 Load, pin, page, and dispatch images.

**Goal:** native dispatch runs resident and paged entries and rejects invalid images.

**Tasks**

- Add the pinned image loader and header parser
- Add executable code and pool windows
- Dispatch through entry offsets and lengths
- Reject malformed pins, handles, and window crossings
- Test an entry beyond the first window

**Proof:** valid paged calls pass and every malformed image fails closed.
**Not here:** sealed backing storage and data-page eviction.

### Phase 3 — Ring ops match the reference

**Covers:** R-4 Run the ML-DSA ring ops with bounded RAM and R-6 Match the prototype and measure cost.

**Goal:** the ML-DSA-44 core op set is bit-exact on device.

**Tasks**

- Add inverse NTT and pointwise entries
- Add accumulating pointwise and MATVEC entries
- Add decompose, make-hint, and use-hint entries
- Run shared host and QEMU differential vectors
- Record image size, RAM, and timing limits

**Proof:** every vector matches and the arena fits the 64 KiB heap.
**Not here:** SLH-DSA, FHE ops, and hardware cycle certification.

### Phase 4 — Native id 3 carries generic core calls

**Covers:** R-5 Expose generic core calls through native id 3 and R-6 Match the prototype and measure cost.

**Goal:** EVM callers can stage buffers and invoke manifest entries.

**Tasks**

- Define manifest op and handle encoding
- Add bounded LOAD and READ requests
- Route operation requests through CoreArena
- Keep prototype and M4 arenas sequential in memory
- Run sentinel differential and negative tests

**Proof:** sentinel calls match direct calls and invalid requests revert.
**Not here:** the prototype SIGN and VERIFY op ids.

### Phase 5 — EVM ML-DSA uses the PIC core

**Covers:** R-7 Call the core from EVM-resident ML-DSA code and R-6 Match the prototype and measure cost.

**Goal:** EVM-resident ML-DSA code produces the prototype signature and verification result.

**Tasks**

- Add a minimal EVM core-call driver
- Connect the M1 signer and verifier when available
- Pin the manifest and image in the contract library
- Run full sign and verify differential tests
- Record final RAM and timing results

**Proof:** the EVM program and prototype agree end to end.
**Not here:** Lean proofs, security reductions, and arch 1.

## Changelog

- 2026-12-31: prototype archived; M4 branch and plan created.
- 2026-12-31: Phase 1 passed. The 256-byte NTT entry ran at two RAM bases.
- 2026-12-31: Phase 2 passed. Strict parsing and 512-byte CoreArena windows ran NTT and paged INTT with exact vectors; bad pins and unknown ops failed closed.
- 2026-12-31: Phase 3 passed. All 11 NTT/INTT/pointwise/MATVEC/rounding entries matched Rust in QEMU. The complete image is 6,464 B and CoreArena is 34,320 B.
- 2026-12-31: Phase 4 passed. Native id 3 completed public NTT/POINTWISE calls, PARAMS, chunked LOAD/READ, and negative tests. Secret inputs and derived outputs reject READ. M4-only, prototype-only, combined, and default QEMU builds pass; CoreArena is 34,516 B with secret metadata.
- 2026-12-31: Phase 5 driver passed. A 220-byte EVM program performed LOAD, NTT, and READ through the interpreter and returned the exact 1,024-byte result. Full Phase 5 remains open because the M1 Solidity signer/verifier is not implemented.
- 2026-12-31: Solidity verifier passed. The 5,949-byte contract verified the frozen ML-DSA-44 signature and rejected a modified message, with every intermediate stage matching Rust. Fourteen PIC entries now cover LinComb, Reduce, and Pack modes. A separate 1,088-byte RETURN test confirms the corrected 2,048-byte top-level cap; nested returns remain capped at 1,024 bytes. Signer integration and hardware cost measurement remain open.
- 2026-12-31: Deterministic signer passed. The contract produced the exact 2,420-byte reference signature on the fourth attempt with 60 hints, and the verifier accepted it and rejected tampering. Current artifacts are 6,097 B signer, 5,935 B attempt helper, and 6,493 B verifier. The PIC image is 8,220 B and CoreArena is 55,188 B. M4-only, default, and combined prototype+M4 QEMU suites pass. Hardware cycle measurement and the Lean/security tracks remain open.
- 2026-12-31: Cost recorded in `docs/plans/lwe-m4-cost.md`: signer replay delta 224,954,647,177 emulated instructions, signer wall 122 s, verifier wall 125 s. Verifier replay aborts inside QEMU, so no verifier instruction delta is claimed. Hardware cycles and stack high-water remain open.
- 2026-12-31: M3 device integration passed. `ShakeNative` uses a packed 200-byte state and opcode 0x21 through a fail-closed Solar EVM-IR transform; the original Solidity permutation remains as the chain fallback. Exact sign/verify vectors still pass. Artifacts are now 4,406 B signer, 4,152 B attempt, and 4,812 B verifier. Plain QEMU wall times are 5 s signer and 5 s verifier; M4-only, default, and combined suites pass in 17.231 s, 6.497 s, and 18.908 s respectively. The EvmSpec/EvmRef model, chain-gas measurement, hardware cycles, and stack high-water remain open.
