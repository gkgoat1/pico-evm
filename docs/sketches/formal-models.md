# Sketch: a Lean model of this Thumb subset, and a Hax baseline

The accepted rule is in [docs/plans/state-machine-and-mpc.md](../plans/state-machine-and-mpc.md). `crates/evm-ref` and `crates/mpc-ref` are the WIP Rust baselines. Equivalence is not claimed. When a published model for the EVM, for this Thumb subset, or for the MPC algebra appears, the tests adopt it. RISC-V is the one public model already named below (Sail, including the Lean export used by xv6iris). Adopting it waits until the guest semantics in this repo stop moving. Nothing here has been proved, and Hax has not been run on this tree.

The interpreter is GNU assembler in `crates/evm-fw/asm/evm.S` and `crates/evm-fw/asm/arith.S`, assembled as Thumb-1 (`.cpu cortex-m0plus`, `.thumb`). During `evm_exec`, `r4` is the frame, `r5` the host, `r6` the code, `r7` the pc. The host (keccak, Merkle, storage, precompiles, calls) is Rust in `crates/evm-rt`. The README states that the assembly was written so it can be proved later, that it has not been proved, and that precompiles and ChaCha20-Poly1305 sit outside that boundary. `crates/evm-ref` is a pointer-free opcode step for a handful of opcodes. It is not a reference interpreter for the assembly, and `model_matches_thumb` returns `None`. The execution engine under QEMU is still the assembly.

## 1. Machine models that can talk about these instructions

The instructions in the two assembly files are a fragment of ARMv6-M Thumb: the 16-bit Thumb encodings, plus the 32-bit encodings ARMv6-M itself includes (`bl` is one of them). Cortex-M0+ has no ARM state, no `IT`, and no `cbz` / `cbnz`. Almost every maintained public Arm model describes A-profile (AArch64, or AArch32 with Thumb-2). A-profile is a different programmer's model from this firmware, including where a 16-bit encoding looks the same.

### Arm's own ASL and the XML / JSON specification

Arm's Architecture Specification Language (ASL) is the language of the A-profile Architecture Reference Manual. The language definition is ASLRef, DDI 0626, with the reference implementation in [`herd/herdtools7`](https://github.com/herd/herdtools7/tree/master/asllib) (`asllib`). ASLRef defines the specification language. A semantics of Cortex-M0+ instructions would be a separate artifact, and this note did not find one written in ASL.

The machine-readable architecture, as linked from the A-profile manual (DDI 0487, issue M.d, 30 September 2026), is an A-profile package dated 2026-09, covering content up to Armv9.6: features, registers, A64 instructions, and A32/T32 instructions, in XML and HTML, plus a JSON Machine Readable Specification. The manual page is [Arm Architecture Reference Manual for A-profile architecture](https://support.arm.com/documentation/ddi0487/md). A32/T32 there is the A-profile instruction set. It includes 16-bit Thumb encodings and also `IT`, conditional execution, and the A-profile exception model. That is a different architecture from ARMv6-M.

Tools that consume that package:

- [`rems-project/asl-interpreter`](https://github.com/rems-project/asl-interpreter) (ASLi) parses and interprets ASL. Its README shows it on the Armv8.6-A specification, unpacked with [`alastairreid/mra_tools`](https://github.com/alastairreid/mra_tools). A parallel unpacker is [`rems-project/mra_tools`](https://github.com/rems-project/mra_tools).
- [`UQ-PAC/aslp`](https://github.com/UQ-PAC/aslp) (ASLp) partially evaluates that ASL, given one opcode, down to "reduced ASL" (simple control flow and scalar bit-vector operations). The README's worked example is an A64 `add`. The paper "Lift-off: Trustworthy ARMv8 semantics from formal specifications" (Lam and Coughlin) is about ARMv8. ASLp emits reduced ASL, and from that LLVM IR in related tools. It does not emit Lean, and the published target is A-profile.

I did not find a public ASL or XML package for ARMv6-M or Cortex-M0+.

### Sail, and the provers it can export to

[Sail](https://github.com/rems-project/sail) is a language for ISA specifications. The project README says a Sail model can be exported to Coq, Isabelle, or HOL4. The [changelog on `sail2`](https://github.com/rems-project/sail/blob/sail2/CHANGELOG.md) adds a separate Lean backend: Sail 0.19 (11 March 2025) calls it highly experimental and says it will likely fail to compile some Sail programs; Sail 0.20.3 (23 September 2026) records further fixes for the Lean and Rocq paths. The HTML manual fetched from the same branch does not document that Lean backend. I did not run `sail --help`.

The public Sail Arm models are [rems-project/sail-arm](https://github.com/rems-project/sail-arm): Sail translations of the A-profile specification for Armv8.5-A, Armv9.3-A, and Armv9.4-A, produced from Arm's ASL and released under a BSD 3-Clause Clear licence by agreement with Arm. I did not find a repository under the `ARM-software` GitHub organisation that holds these models. I also did not find a checked-in Lean export of `sail-arm`.

The Sail Lean backend has been used on RISC-V. [mit-pdos/xv6iris](https://github.com/mit-pdos/xv6iris/blob/lean/README.md) (Lean branch) reasons about xv6-riscv binaries in Lean 4 against a Sail RISC-V model compiled with Sail's Lean backend. That README also says the backend they need short-circuits `&&` / `||` only after a patch (`zeldovich/sail`, branch `lean-short-circuit`) on top of Sail commit `5745ea9e`. That is evidence the Lean backend can carry a large RISC-V model. The ISA in that development is RISC-V.

A University of Hannover thesis page, ["Implementation of an ARMv6-M SAIL-Model for Fault Injection using FAIL*"](https://www.sra.uni-hannover.de/Theses/2025/BA-FI-arm-sail.html) (Carsten Drewes, status "abgeschlossen"), describes the goal of an ARMv6-M Sail model because the Sail models plugged into FAIL* were Armv8.5-A, Armv9.3-A, and Armv9.4-A. The page does not link a repository. I did not find a public ARMv6-M Sail model.

Older handwritten Sail exists for a user-mode Armv8-A fragment (still A-profile). Sail's other large models are RISC-V, CHERI, Morello, and fragments of x86, MIPS, and Power. None of those is Thumb-1.

### Isla and Islaris

[Isla](https://github.com/rems-project/isla) is a symbolic executor for Sail. `isla-axiomatic` evaluates relaxed-memory litmus tests. The documented Arm model is Armv8-A (snapshots in [rems-project/isla-snapshots](https://github.com/rems-project/isla-snapshots)). Isla produces SMT-constrained traces.

[Islaris](https://github.com/rems-project/islaris) (PLDI 2022, [doi:10.1145/3519939.3523434](https://doi.org/10.1145/3519939.3523434)) takes those traces and proves machine code in Iris, in Coq. The paper and the repository cover Armv8-A and RISC-V. The build instructions ask for `aarch64` and `riscv64` assemblers. There is no Thumb target.

### Anthony Fox's L3 model, in HOL4

This is the one public model whose subject is the same architecture as the firmware.

Anthony Fox specified ISAs in L3 and exported them to HOL4. The HOL4 tree still contains the Cortex-M0 model at [`examples/l3-machine-code/m0`](https://github.com/HOL-Theorem-Prover/HOL/tree/develop/examples/l3-machine-code/m0) on the `develop` branch (fetched 7 December 2026): a step function, a decompiler, and a separation-logic-style program logic. The generated `m0.sml` in that tree is stamped 22 June 2017. I did not check later commit dates. The file is HOL4 (Standard ML script), plus an OpenTheory package description (`m0-model.thy`) whose `show` line is `HOL4`. I did not find a separate Isabelle/HOL development of this M0 model. L3 as a tool has had an Isabelle export; that is a property of the tool, and I did not find M0 sources checked in as Isabelle theories.

The model is the ARMv6-M programmer's model: Thumb state, the APSR flags `N Z C V`, the Thumb bit `T` in the PSR, main and process stack pointers, and the M-profile exception names (`HardFault`, `SVCall`, and the rest). Campbell and Stark's "Randomised testing of a microprocessor model using SMT-solver state generation" ([FMICS 2014](https://homepages.inf.ed.ac.uk/bcampbe2/rems/fmics2014.pdf), [journal version](https://homepages.inf.ed.ac.uk/bcampbe2/rems/scico2015.pdf)) tested `NextStateM0` against Cortex-M0 chips from several manufacturers, including cycle counts. Their talk notes that ARMv6-M is the 16-bit Thumb instructions of ARMv7-M except `CBZ`, `CBNZ`, and `IT`, plus a number of 32-bit encodings that use Thumb-2 technology. Fox's ITP 2015 paper, ["Improved Tool Support for Machine-Code Decompilation in HOL4"](https://acjf3.github.io/papers/itp15.pdf), lists this ARMv6-M model in the same table as the much larger ARMv7 L3 model. The validation harness is [bacam/m0-validation](https://bitbucket.org/bacam/m0-validation). The REMS page [Architectural Multiprocessor Semantics](https://www.cl.cam.ac.uk/~pes20/rems/index_task2.html) points at the same L3 models.

The same HOL tree also has:

- `examples/l3-machine-code/arm` and `monadic-arm`: ARMv7-A, with Thumb-2. The earlier monadic paper, Fox and Myreen, ["A Trustworthy Monadic Formalization of the ARMv7 Instruction Set Architecture"](https://www.cl.cam.ac.uk/~mom22/itp10-armv7.pdf) (ITP 2010), says that model covers Thumb-2 and does not cover the ARMv7-M profile.
- `examples/l3-machine-code/arm8`: an AArch64 L3 model, with an ASL-equivalence proof script under `arm8/asl-equiv`.

HOL4 is the prover. There is no Lean port of `m0` in that tree.

A later agent could use `NextStateM0` as an external oracle for the handful of encodings this firmware emits. Importing the whole HOL4 development into Lean is a different, larger project, and this sketch does not ask for it.

### CompCert (Coq / Rocq)

[CompCert](https://github.com/AbsInt/CompCert) is a verified C compiler. Its correctness theorem, stated in the [manual](https://compcert.org/man/manual001.html), relates CompCert C to the Asm language of the chosen target. Asm has a Coq semantics for the instructions CompCert emits. The targets named in `configure` include `armv6` (ARMv6 + VFPv2, "Thumb mode not supported"), `armv6t2`, `armv7a`, `armv7r`, `armv7m`, and AArch64. `driver/Driver.ml` accepts `-mthumb` only when the model is not `armv6`, and the comment there says Thumb needs ARMv6T2 or ARMv7. That Thumb is Thumb-2. CompCert's `armv6` path is ARM state, with VFP, which Cortex-M0+ does not implement. The Asm semantics cover the instructions the compiler chooses to emit. They specify CompCert's Asm language for those targets.

### Bedrock2 (Coq)

[bedrock2](https://github.com/mit-plv/bedrock2) is a small C-like language with a program logic and a verified compiler to RISC-V, in Coq, connected to the Kami RISC-V processor. The README describes that RISC-V pipeline. It does not contain an Arm semantics.

The earlier Bedrock system (a different codebase, linked from that README) grew an unverified Thumb-2 backend in Benjamin Barenblat's 2013 thesis, ["Memory-Safe Microcontroller Applications with the Bedrock Structured Programming System"](https://css.csail.mit.edu/6.888/2015/papers/bbaren.pdf), aimed at a Cortex-M3. The thesis says the backend was not proved, because there was no formal target semantics. That backend is Thumb-2 for an M3, in the earlier Bedrock system.

### ACL2

The ACL2 books contain an in-progress ARM32 model, documented at [Arm32](https://acl2.org/doc/index-seo.php?xkey=ARM____ARM32). It follows the ARMv7-A and ARMv7-R manual. The page says the model defines ARM-state encodings and does not yet model Thumb encodings (the IT-state field is present and unused). The instruction set it defines is ARM state for ARMv7-A and ARMv7-R.

### Isabelle, beyond Sail's exporter

Sail can emit Isabelle, as its README says, for the models Sail actually has. Those Arm models are A-profile.

The seL4 specification published as ["Abstract Formal Specification of the seL4/ARMv6 API"](https://sel4.systems/Info/Docs/seL4-spec.pdf) is an Isabelle/HOL specification of the kernel API on an abstract ARMv6 machine. It describes the kernel interface: registers and memory as the kernel sees them. Instruction decoding for Thumb is outside that document.

### Lean 4, specifically

I did not find a public Lean 4 semantics of ARMv6-M, Thumb-1, or Cortex-M0+. The Lean artifacts that do exist nearby are:

- Sail's experimental Lean backend, exercised in public on RISC-V (xv6iris), with no Arm export found.
- Hax's Lean backend, which translates Rust. That is the next section.

A project-owned Lean semantics of the instructions this assembly actually emits is the gap a later agent would fill. The instruction list is in section 3.

### Where each model sits

| Source | System | What it covers that matters here |
| --- | --- | --- |
| Arm ASL / XML / JSON, DDI 0487 M.d | ASL, the specification language | A-profile, up to Armv9.6, including A32/T32. No ARMv6-M package found. |
| ASLRef (`herdtools7` `asllib`) | OCaml reference for ASL1 | The ASL language definition. |
| ASLi, mra_tools | ASL interpreter | A-profile specs, demonstrated on v8.6-A. |
| ASLp | Reduced ASL, then other IRs | A-profile opcodes, example is A64. No Lean output. |
| Sail | Exporters: Coq, Isabelle, HOL4; experimental Lean since 0.19 | Tool. Arm models are separate. |
| sail-arm | Sail | Armv8.5-A, Armv9.3-A, Armv9.4-A. |
| Isla | SMT traces from Sail | Armv8-A and RISC-V. |
| Islaris | Coq, Iris | Armv8-A and RISC-V machine code. |
| Fox L3 `m0` | HOL4 | Cortex-M0 / ARMv6-M Thumb, chip-tested. Generated file stamped 2017. No Lean port found. |
| Fox L3 `arm`, `arm8` | HOL4 | ARMv7-A (Thumb-2) and AArch64. |
| CompCert Asm | Coq | Instructions CompCert emits. `armv6` is ARM state; Thumb means Thumb-2. |
| bedrock2 | Coq | RISC-V. |
| Barenblat's Bedrock backend | Unproved compiler backend | Thumb-2 for Cortex-M3. |
| ACL2 ARM32 | ACL2 | ARMv7-A/R, ARM state. Thumb encodings absent. |
| seL4 ARMv6 spec | Isabelle/HOL | Kernel API on an abstract machine. |
| Sail Lean backend, xv6iris | Lean 4 | RISC-V, from Sail. No Arm model found. |
| Hax / Aeneas | Lean 4, F*, Rocq, others | Rust. See below. |

## 2. Hax

Hax is the extraction toolchain that grew out of hacspec. Hacspec was a pure functional subset of Rust for cryptographic specifications ([hacspec/hacspec](https://github.com/hacspec/hacspec)). Hax translates a larger subset of Rust into prover languages. The paper is Bhargavan et al., ["hax: Verifying Security-Critical Rust Software using Multiple Provers"](https://eprint.iacr.org/2025/142) (ePrint 2025/142).

The repository the current README tells you to clone is [pereq-dev/hax](https://github.com/pereq-dev/hax). The README fetched from `cryspen/hax` points at that same clone URL. The manual's Lean quick start is [hax.cryspen.com/manual/lean/quick_start](https://hax.cryspen.com/manual/lean/quick_start/). The changelog used below is [pereq-dev/hax `CHANGELOG.md`](https://github.com/pereq-dev/hax/blob/main/CHANGELOG.md).

### What it extracts

From the README on 7 December 2026, `cargo hax into BACKEND` is the translation command:

| Backend | Command | Status in the README |
| --- | --- | --- |
| Lean, via Charon and Aeneas | `cargo hax into lean` | Recommended Lean path |
| Lean, hax engine | `cargo hax into legacy-lean` | Older path; the README says to prefer `lean` |
| F* | `cargo hax into fstar` | Stable |
| Rocq / Coq | `cargo hax into coq` | Experimental |
| ProVerif | `cargo hax into proverif` | Experimental |
| SSProve | `cargo hax into ssprove` | Experimental |
| EasyCrypt | `cargo hax into easycrypt` | Experimental |

Release 0.4.0 (4 September 2026) is the one that made Charon + Aeneas the `lean` backend and renamed the engine path to `legacy-lean`. From that release on, the Lean path needs the `cargo-hax` binary; Charon and Aeneas are downloaded as tools. Release 0.5.0 is dated 9 November 2026. The unreleased changelog notes, as fetched the same day as this sketch, move that Lean path to Lean 4.36.0 and a Charon nightly dated 2026-12-03.

The Lean quick start says `cargo hax into lean` writes a Lake package (by default under `proofs/lean`) with an `Extraction/` tree that hax overwrites, a `Verification/` tree for handwritten proofs, and an `Assumptions/` tree for models of external definitions. Aeneas turns Rust borrows into pure functions that return updated values, wrapped in a `Result` so overflow and other panics are explicit. The draft report "Scaling Verification of Cryptographic Software with Aeneas, Rust, and Lean" (September 2026, [arXiv:2609.15648](https://arxiv.org/html/2609.15648)) describes that translation and the `verify::opaque` attribute: Aeneas emits only a signature, and a person writes the Lean model by hand under `Assumptions/`.

### What Rust it accepts

The README's stated aim is "full Rust", with one exception called out in the text: `&mut T` is forbidden on return types and when aliasing ([pereq-dev/hax issue 420](https://github.com/pereq-dev/hax/issues/420)). Unsupported features are tracked as `unsupported-rust` issues.

That sentence is wider than the Lean path. Three documents, read together, bound what a baseline in this repository could hope to extract:

- The hax engine's accepted AST is described at [pereq.dev/hax/dev/ast_ebnf](https://pereq.dev/hax/dev/ast_ebnf/). Footnote (b) on that page says there is no support yet for raw pointers, `async` / `await`, `static`, `extern`, or `union` types. That page describes the engine, which is the `legacy-lean` / F* / Rocq path. ePrint 2025/142 says the same about raw pointers and dynamic dispatch.
- The Lean quick start gives `unsafe` and interior mutability as examples of Rust that hax does not support, and tells you to extract a subset of a crate with `--start-from` or a `hax.toml` scenario.
- The September 2026 Aeneas report says Aeneas supports nested borrows, loops (translated to recursion), traits, and mutable iterators, and that it has limited support for `unsafe` and does not support raw pointers, interior mutability, or concurrency. Functions outside that subset are modelled by hand. An open Aeneas pull request, [AeneasVerif/aeneas#976](https://github.com/AeneasVerif/aeneas/pull/976) (May 2026), discusses translating some raw-pointer casts and is marked as not requesting merge. It is not released support.

`no_std` is not, by itself, on the rejected list in the README. A closed issue, [pereq-dev/hax#2021](https://github.com/pereq-dev/hax/issues/2021), showed that the `refinement_type` macro emitted `std::ops::Deref` and broke `#![no_std]` crates; the follow-up changed that macro toward `core::ops::Deref`. That issue is about one macro. It says nothing about whether an embedded crate extracts. This repository has not tried either outcome.

### What that means for `crates/evm-rt`

The stable ABI in `crates/evm-rt/src/abi.rs` is the opposite of the documented subset. `EvmFrame` and `EvmHost` are `#[repr(C)]` structs full of raw pointers. The host operations are `extern "C" fn` function pointers (`FnSload`, `FnSstore`, `FnKeccak`, `FnCall`, `FnQuery`, `FnLog`). The engine footnote rejects raw pointers and `extern`. The Aeneas report rejects raw pointers. A later agent should expect `cargo hax into lean` to refuse this file, or to accept it only by marking the pointer code opaque. That expectation has not been tested by running the tool.

The baseline worth extracting is a new, small Rust interpreter of opcode effects, written to the subset Aeneas documents: owned byte arrays and slices, `Result` for the status codes, loops over words, no raw pointers, no `extern` block, no returned `&mut`. It can live as a host crate. It does not have to compile for `thumbv6m-none-eabi`, and it does not replace the assembly.

## 3. An equivalence sketch for this repository

The claim worth aiming at is narrow. A Rust function describes the effect of one EVM opcode on the frame. Hax extracts that function to Lean. A separate, hand-written Lean semantics describes only the Thumb instructions the assembly uses. Each opcode handler in `evm.S` is shown to establish the same relation on the stack, the memory, the pc, and the status as the extracted function. Host calls are the same axioms on both sides.

This sketch does not ask anyone to prove the Sail Arm model, the Fox HOL4 model, or the A-profile ASL. Those are sources and oracles. The semantics to own is the fragment below.

### The Thumb fragment the assembly actually uses

Counted from `evm.S` and `arith.S` as they stand in this tree (mnemonics after stripping comments; `LOGIC` in `arith.S` expands to one of `ands`, `orrs`, `eors`):

- Loads and stores: `ldr` with `[Rn, #imm]`, `[Rn]`, `[Rn, Rm]`, and `ldr Rt, =literal`; `ldrb` with `[Rn, Rm]`, `[Rn]`, and `[Rn, #imm]`; `str` with `[Rn, #imm]` and `[Rn]`; `strb` with `[Rn, Rm]`, `[Rn]`, and `[Rn, #imm]`.
- Moves: `movs Rd, #imm` (flags); `mov Rd, Rm` between low registers and from a high register (the ARMv6-M register move, which does not write the flags). Both spellings occur, and they are different instructions.
- Arithmetic: `adds` (immediate, three-register, and a register plus a small immediate); `subs` in the same three shapes; `add sp, #imm` and `sub sp, #imm` (the SP forms, which do not write flags).
- Shifts and logic: `lsls Rd, Rm, #imm` and `lsls Rd, Rs`; `lsrs Rd, Rm, #imm`; `ands`, `orrs`, `eors` on low registers; `mvns`; `negs`; one `muls`; one `tst`; `cmp` against an immediate or a low register.
- Branches: `b`, `beq`, `bne`, `bcs`, `bhs`, `blo`, `bhi`, `bls`. (`bhs` and `bcs` are the carry-set spelling; `blo` is the carry-clear spelling. The sources use more than one spelling.)
- Calls: `push` and `pop`, including forms that save `lr` and return through `pc`; `bl` to a label; `bx` to a register or `lr`; `blx` to a register.

`adcs`, `sbcs`, `asrs`, `rors`, `adr`, `cbz`, `cbnz`, `it`, and `rev` do not appear. `arith.S` says the multi-byte add and sub keep the carry in a byte. APSR.C is whatever the last flag-setting Thumb instruction wrote. Flag-setting instructions still matter wherever a later `beq`, `bhs`, or `blo` reads them.

Assembler forms the semantics has to see, because they are how control and constants are encoded:

- `.ltorg` and `ldr Rt, =...`, which become PC-relative loads from a literal pool placed in the instruction stream.
- `.word` tables, including `evm_op_table` and `evm_abi_offs`.
- The Thumb bit. Handlers are entered through addresses written as `symbol+1` (`ldr r0, =evm_loop+1`, and every `.word op_*+1` in the dispatch table). `BINOP` / `UNOP` also set bit 0 with `movs` / `orrs` before `bx`. On ARMv6-M, `bx` and `blx` read that bit. A cleared bit is a fault. Cortex-M0+ never runs ARM state.

A semantics of the source mnemonics still leaves the assembler and the linker in the trusted base, because pool placement, relaxation, and the encoding of `mov` versus `movs` are decisions GAS makes. An agent who wants a tighter statement can freeze the encodings from a disassembly of the linked image and give the Lean semantics those encodings. That list should be regenerated when the assembly changes. It was not generated for this sketch.

### The baseline

The baseline is a Rust function per opcode, or one `step` function, over an explicit frame:

- Stack: a sequence of 32-byte words, length at most 128, the cap in the README.
- Memory: a byte buffer, length at most 8192, with the same expansion rule the assembly implements (zero-fill on grow, halt when the cap is exceeded).
- Code: a byte slice and a pc.
- Status: the small integer codes the handlers already return in `r0` (the assembly uses distinct values for stack underflow, overflow, out-of-gas is absent, bad jump, and so on; the baseline should use those same codes).
- Host: six operations with the types of the function pointers in `EvmHost`, written as ordinary Rust functions so they can be marked opaque: `sload`, `sstore`, `keccak`, `call`, `query`, `log`.

The baseline describes opcode effects on the EVM frame. Register allocation stays in the assembly. Arithmetic that `evm.S` performs by `bl` into `arith.S` (`evm_u256_add`, `evm_u256_mul`, and the rest) can be ordinary Rust on `[u8; 32]` in the baseline. The correspondence to `arith.S` is a separate simulation, under the calling convention stated at the top of both files: `r4`–`r7` preserved, the stack pointer 8-byte aligned at every `bl`, arguments and results in `r0`–`r3` and in the scratch buffer.

`r5` also has a trace field at offset 24. The loop calls it through `blx` when the pointer is non-zero. The axiom list above leaves it as "null means do nothing". It is a seventh call site, used for tests.

### The simulation

Fix a correspondence between a Lean machine state and a baseline state:

- `r4` points at a frame whose fields sit at the offsets in `evm_abi_offs` (the same numbers as `thumb_frame_offsets()` in `abi.rs`: address at 96, caller at 116, origin at 136, value at 156, frame size 188).
- `r6` is the code base, `r7` is the pc, already advanced past the opcode, as the file header says.
- `r5` points at the host table. The slots used by `blx` are `sload` at 0, `sstore` at 4, `keccak` at 8, `call` at 12, `query` at 16, `log` at 20, and the user pointer at 28. That layout is the comment in `abi.rs`.
- The EVM stack and memory are the byte regions the frame points at.
- Other registers and the stack slot below `sp` are caller-saved scratch, except where a handler's own prologue says it saves them.

One opcode step starts at the `bx` into the handler (the dispatch in `evm_loop`) and ends at the `bx` to `evm_loop+1` or `evm_halt+1` (the `DONE` macro, and the direct `bx` in `STOP` / `INVALID`). The theorem for a handler is: if the correspondence holds on entry, and each `bl` into `arith.S` meets its specification, and each `blx` through the host table is interpreted as the matching axiom, then the correspondence holds on exit, the baseline `step` returns the same status, and the sequence of axiom calls (operation, arguments, results) is the same.

The axioms are Lean specifications of those six operations. `sload(user, address, key, dest)`, `sstore(user, address, key, value)`, `keccak(user, data, len, dest)`, `call(user, request)`, `query(user, query)`, and `log(user, request)` are Lean constants with the argument order the assembly already uses. Their Rust bodies in `evm-rt` (Merkle checks, ChaCha, precompiles, the storage map) stay outside the proof, which matches the boundary the README already draws.

Dispatch itself is one more theorem: the word loaded from `evm_op_table[opcode]` is the address of the handler with bit 0 set, and `bx` of that word enters that handler in Thumb state. The table is data, built with `.word op_*+1`.

### What stays trusted

A proof in this shape would still assume:

- The GNU assembler and the linker: encodings, literal-pool placement, relocation of `bl` between `evm.S` and `arith.S`, and the meaning of `symbol+1`.
- `rustc`'s `extern "C"` ABI for `thumbv6m-none-eabi`: which registers carry arguments, 8-byte stack alignment at calls, and the Thumb bit on function pointers created by Rust. The assembly sets that bit on its own labels. It loads Rust function pointers from the host struct and `blx`s them as they are.
- The hand-written Lean semantics of the Thumb fragment, until someone relates those definitions to Fox's `NextStateM0` or to silicon.
- The host axioms. The Rust behind `sload`, `sstore`, `keccak`, `call`, `query`, and `log` is not extracted. Precompiles and ChaCha stay outside, as the README says.
- The gap between the QEMU run and the chip. The README says the QEMU machine is MPS2-AN385 with `-cpu cortex-m3`, because that machine has no M0+ model, while the image is assembled as Thumb-1. A passing QEMU run is evidence about that Cortex-M3 model executing Thumb-1 encodings.
- The two link maps. The QEMU image is linked at address 0 (`crates/evm-fw/memory.x`). The device map is `link/rp2040.x`, flash at `0x10000000`. A proof about one linked image does not mention the other until the addresses are parameters.

## 4. Optional milestones

These are optional ideas a later agent could pick up. They are ordered so that each one leaves a checkable artifact. They are not scheduled work.

1. Freeze encodings. Disassemble the linked QEMU image and list every instruction encoding the two assembly files actually produce. Diff that list against the mnemonic list in section 3. The Lean semantics should be indexed by encodings if the goal is to talk about the binary, and by mnemonics if the goal is to talk about the `.S` files. Write down which one was chosen.
2. Write the baseline for a few opcodes first (`ADD` / `SUB` / `MUL`, `PUSH1`, `JUMPI`, `SLOAD`), as safe Rust on byte arrays, and run `cargo hax into lean` on only those functions. Record the extractor version and the first construct it rejects. Adjust the baseline until extraction produces a Lake package that `lake build`s. Keep `abi.rs` out of the extraction.
3. Define the Lean Thumb fragment for the encodings those handlers use (`ldr` / `str` / `ldrb` / `movs` / `adds` / `lsls` / `cmp` / `b` / `bl` / `bx`, plus the literal-pool form). State bit 0 of `bx` explicitly. Check each definition against one external oracle: a single step of Fox's `NextStateM0` for that encoding, or a single step under QEMU. The oracle checks the definitions. The Lean proof takes the definitions as the semantics.
4. Prove one handler. `BINOP` plus `op` for addition is a reasonable first target: pop two words, `bl` to `evm_u256_add`, push, return to `evm_loop` or `evm_halt`. The `arith.S` call can still be an assumption at this step.
5. Prove the dispatch loop: fetch byte at `r6 + r7`, load `evm_op_table`, `bx`, including the trace call when the pointer is non-zero and the skip when it is zero.
6. Give `arith.S` a calling-convention specification (preserves `r4`–`r7`, 8-byte aligned `sp`, scratch in the frame). Prove the word operations the opcodes use against the same Rust functions the baseline uses, extracted the same way, or against Lean definitions written to match them. `evm_u256_mul`, `divmod`, `addmod`, `mulmod`, and `exp` are the large ones; byte-wise `add` and `sub` are the small ones.
7. Install the six host axioms as Lean constants and thread them through `SLOAD`, `SSTORE`, `KECCAK256` (`op_sha3` in the table), `CALL` / `STATICCALL` / `DELEGATECALL`, the `query` opcodes, and `LOG`. Stop there. Precompiles, ChaCha, the Merkle checker, and the storage codec remain axioms or stay out of the development.

## 5. Open problems

**Thumb bit on function pointers.** Every internal transfer in `evm.S` uses an address with bit 0 set, either by writing `label+1` or by `orrs` with 1. Rust function pointers in the host struct are not adjusted in the assembly; `blx` receives whatever `rustc` stored. The simulation has to take, as an assumption, that those pointers have bit 0 set and refer to the intended Rust functions. A model that ignores bit 0 will accept a binary that faults on the chip. Fox's M0 model includes the `T` bit in the PSR; a project-owned semantics should include it too, at least for `bx` and `blx`.

**Literal pools.** `DONE`, `BINOP`, and `UNOP` end with `.ltorg`. `ldr r0, =evm_loop+1` and `ldr r0, =0x45564D31` are pool loads, not immediate moves (Thumb-1 `movs` cannot materialise an arbitrary 32-bit constant). The pool is data sitting among instructions, and GAS chooses where. A mnemonic semantics that treats `ldr r0, =expr` as "r0 becomes expr" is hiding that choice. A binary semantics has to treat the pool as memory and the PC-relative load as a real load. Either choice should be written down, because mixing them makes the simulation talk about a different program than the linker emitted.

**`arith.S` is a separate translation unit.** `evm.S` calls `evm_u256_addmod`, `evm_memcpy`, `evm_bzero`, and the other `evm_u256_*` symbols by `bl`. The linker resolves them. A proof of `evm.S` alone cannot see the body of `arith.S`. The composition is the calling convention in the file headers, plus the linker, plus the Thumb bit on the callee. Proving the two files as one instruction stream means proving a property of the linked image, which brings the linker into the statement rather than only into the trusted base.

**The Rust baselines are unfinished.** `crates/evm-ref` steps a handful of opcodes on byte arrays, with no raw pointers, so a later Hax run has a target that is not `abi.rs`. `crates/mpc-ref` checks the XOR-share algebra against itself. Neither crate is wired to a prover. Host tests of `evm-rt` still cover keccak, Merkle, storage, precompiles, and word arithmetic, and they do not execute the assembly. A simulation has something to point at, and nothing it can yet claim equivalent.

**Hax may reject the current assembly-facing ABI.** `abi.rs` is raw pointers and `extern "C"` function pointers, which is the fragment the hax engine footnote and the Aeneas report both decline. The useful extraction target is a new baseline written without those types. Whether that baseline extracts, and which iterator or loop forms Aeneas still refuses, is unknown until milestone 2 is actually run. Opaque host functions push the Rust host back into the trusted base, which is acceptable for the six axioms and useless if the thing marked opaque is the opcode itself.

**Two further gaps, smaller than the five above.** The QEMU CPU is a Cortex-M3 model running a Thumb-1 image, so a step-level diff against QEMU does not pin down M0+-only faults (alignment, the missing Thumb-2 encodings, the exception model). And the proof boundary in the README already excludes precompiles and ChaCha; a simulation that inlines them would be a different project.

## Sources checked for this note

Arm collateral: [DDI 0487 M.d](https://support.arm.com/documentation/ddi0487/md), [ASLRef in herdtools7](https://github.com/herd/herdtools7/tree/master/asllib).

Sail and ASL tooling: [rems-project/sail](https://github.com/rems-project/sail), [sail changelog](https://github.com/rems-project/sail/blob/sail2/CHANGELOG.md), [rems-project/sail-arm](https://github.com/rems-project/sail-arm), [rems-project/asl-interpreter](https://github.com/rems-project/asl-interpreter), [alastairreid/mra_tools](https://github.com/alastairreid/mra_tools), [rems-project/mra_tools](https://github.com/rems-project/mra_tools), [UQ-PAC/aslp](https://github.com/UQ-PAC/aslp), [rems-project/isla](https://github.com/rems-project/isla), [rems-project/islaris](https://github.com/rems-project/islaris), [Islaris, PLDI 2022](https://doi.org/10.1145/3519939.3523434), [xv6iris Lean README](https://github.com/mit-pdos/xv6iris/blob/lean/README.md), [Hannover ARMv6-M Sail thesis page](https://www.sra.uni-hannover.de/Theses/2025/BA-FI-arm-sail.html).

HOL4 and the M0 model: [HOL `examples/l3-machine-code/m0`](https://github.com/HOL-Theorem-Prover/HOL/tree/develop/examples/l3-machine-code/m0), [Fox, ITP 2015](https://acjf3.github.io/papers/itp15.pdf), [Fox and Myreen, ITP 2010](https://www.cl.cam.ac.uk/~mom22/itp10-armv7.pdf), [Campbell and Stark, FMICS 2014](https://homepages.inf.ed.ac.uk/bcampbe2/rems/fmics2014.pdf), [journal version](https://homepages.inf.ed.ac.uk/bcampbe2/rems/scico2015.pdf), [m0-validation](https://bitbucket.org/bacam/m0-validation), [REMS ISA page](https://www.cl.cam.ac.uk/~pes20/rems/index_task2.html).

Other provers: [CompCert](https://github.com/AbsInt/CompCert), [CompCert manual](https://compcert.org/man/manual001.html), [bedrock2](https://github.com/mit-plv/bedrock2), [Barenblat thesis PDF](https://css.csail.mit.edu/6.888/2015/papers/bbaren.pdf), [ACL2 ARM32](https://acl2.org/doc/index-seo.php?xkey=ARM____ARM32), [seL4 ARMv6 API specification](https://sel4.systems/Info/Docs/seL4-spec.pdf).

Hax: [pereq-dev/hax](https://github.com/pereq-dev/hax), [Lean quick start](https://hax.cryspen.com/manual/lean/quick_start/), [engine AST notes](https://pereq.dev/hax/dev/ast_ebnf/), [ePrint 2025/142](https://eprint.iacr.org/2025/142), [Aeneas report, September 2026](https://arxiv.org/html/2609.15648), [hacspec/hacspec](https://github.com/hacspec/hacspec).
