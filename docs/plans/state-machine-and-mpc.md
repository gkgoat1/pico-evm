# State machine and in-EVM MPC

Accepted direction for later agents. The sketches in `docs/sketches/` are the research record. Where a sketch disagrees with this file, this file wins.

This document does not itself change the Thumb interpreter. `evm_exec` is still one synchronous entry. The yield, the pipe, Floram, and the guest are specified here so a later change can implement them without re-deciding them. What already exists in the tree is the host build library (`crates/evm-build`), a pointer-free opcode baseline (`crates/evm-ref`), and an MPC guest baseline (`crates/mpc-ref`). Those two baselines are work in progress. They do not claim equivalence with the assembly or with the EVM.

## 1. Interpreter state machine

The wait path is a pending status, not a fiber. A second 48KB stack does not fit beside the pool, the code arena, the 64KB heap, and the current stack. Those four already sum to about 201KB of the 264KB SRAM. Embassy stays stackless. What a task stores across a wait is the I/O buffer plus a resumption record of a few dozen bytes per depth (`MAX_DEPTH` is 4). The EVM memory, operand stack, and scratch stay in the one existing `ExecPool`.

The proof gets harder on purpose. Today `crates/evm-fw/asm/evm.S` is one entry, `evm_exec`, and a host `blx` returns an `i32`. After the yield exists, the proof object includes the resumption record: a later entry must accept only a record this image wrote, at an enumerated suspend site. Do not spill the raw register file.

Suspend rule:

- Every host `blx` is a clean point. The handler writes a continuation tag and the few values it still needs into the frame scratch (384 bytes, already per depth) before the call. Temporaries in `r0`–`r3` are dead across that call.
- Host `i32`: `0` means the call finished, `1` means pending, negative means the existing host fault (`ST_HOST` is 8). `1` is not `ST_REVERT`. It is only a callback result.
- On pending, assembly stores the tag, `pc`, depth, and the frame and host pointers, then returns a new interpreter result `ST_PENDING` (9). It does not halt and does not roll the journal back.
- Resume reloads `r4`–`r7` from the saved frame and host pointers and dispatches on the tag. Nested `CALL` is another record in the depth stack, not a C frame that has to stay live. `ffi_call` returns pending upward instead of blocking inside the child.
- Fetch and storage callbacks still must not call `evm_exec`. Resume runs in thread mode, never from an interrupt.

Implemented. On the QEMU image, `sload-pending` parks one `SLOAD`, the firmware fills the word from the in-image store, and `evm_resume` continues. `sload-pending-call` does the same inside a nested `CALL`: `ffi_call` returns pending upward, the child is resumed first, then the parent. The opcode and Solidity suite still prints `ok`. A host callback result of `1` is pending. `ST_PENDING` is 9. The record is `evm_yield`, one 32-byte slot per depth, and the saved stack pointer is per depth so a nested `evm_exec` can unwind without discarding the parent. Fetch and storage still do not call `evm_exec`. Resume runs on the firmware thread.

## 2. Events, and two ways to run more than one machine

Incoming bytes are events, not a call into whichever contract the network task happens to be in. A dedicated ingress task reads the firmware-agnostic pipe, parses a contract or session id, and enqueues the payload for that id. The same shape covers a storage completion, a triple-pool watermark, and a server I/O message. The ingress task does not call `evm_exec`.

The pool cannot be copied per contract. Parallelism is over resumption records, which are small, not over `ExecPool`. Only one record is inside `evm_exec` at a time. Two schedulers stay in the design until a measurement picks one:

- One embassy task per contract. The task's future holds that contract's record and sleeps until its event arrives. The tasks share the pool by running one at a time.
- One embassy task and an array of records. The task walks the array whenever the ingress queue is non-empty.

The benchmark is on the QEMU image with the duplex pipe: wake latency and rounds completed for the same scripted event trace under both schedulers. RAM of a second pool is not the comparison.

```mermaid
flowchart LR
  ingress[Ingress task]
  queue[Event queue]
  sched[Record scheduler]
  exec[evm_exec]
  pool[One ExecPool]
  ingress --> queue
  queue --> sched
  sched -->|one record at a time| exec
  exec --> pool
  exec -->|ST_PENDING| sched
```

## 3. What the shares actually run

FHE libraries stay out of the image. The program that runs under MPC is a nested RV32IM guest (base integer plus multiply and divide, no atomics, no compressed encodings). It is the rare path. XOR shares of its registers and RAM persist in sealed storage across connections, so a later session resumes the machine instead of booting it. It runs to refresh triples, to derive keys, to take server I/O, and to bootstrap a heavier scheme whose program is committed but not linked.

Two parties, semi-honest. The device holds one XOR share. The server holds the other. A cheating server can lie. A later contract can add MACs on the same pipe without a new native ABI.

Share word and field:

- One share is one 256-bit EVM word. Addition in `GF(2^256)` is the XOR opcode. All 256 bits are payload. There is no carry and no prime modulus, so `ADDMOD` and `MULMOD` are the wrong opcodes for this algebra.
- A secret-by-secret product costs one Beaver triple. Multiplying by a value both parties already know is local, on each side's own share. The public product of two opened values is local too.
- Field multiplication is carryless multiply modulo one fixed irreducible. It is not the EVM `MUL` opcode. The guest and the driver implement it in checked Solidity (shifts and XORs). Slow is acceptable. The host baseline in `crates/mpc-ref` uses the polynomial `x^256 + x^10 + x^5 + x^2 + 1`.
- RV32IM bitwise AND is not that field product. A field multiply mixes bits. The driver keeps a second triple kind, same width, same XOR sharing: `c = a AND b` as 256 parallel `GF(2)` products in one word. One such triple covers 256 independent AND gates. Field triples and bitwise triples are not interchangeable. Shifts and XOR of secret data by a public amount stay local.

Triple refill:

- Both kinds live in a sealed pool with a watermark. When the watermark hits, a committed refill program runs inside the guest. It is not `libOTe` and it is not a native plugin.
- The protocol is semi-honest characteristic-2 triple generation from OT extension, as in Keller, Orsini, and Scholl (eprint 2015/901). libOTe's silent-OT and Foleage binary triples are host references for that guest, not firmware dependencies.
- The pool is large so refill is rare. Shares of unused triples survive disconnects the same way RAM shares do. The device never stores the server's half, and the server never sees the storage key.

Roles:

- Key derivation is a device private input. The server contributes no key material. The KDF runs as guest code, or the device shares a derived output as `key XOR mask` and keeps the mask. The storage key does not cross the pipe in the clear.
- I/O is the server's private input and output. The device sees its share, not the server's cleartext.
- Code pinning: the guest image is not a separate firmware blob. `crates/evm-build` writes it into a generated Solidity library, and Solar compiles that library into the contract. The library also carries the keccak pin of those bytes. The driver refuses a stream whose hash does not match the pin. An FHE bootstrap is this kind of guest. It can be slow, it is not linked into the image, and it does not have to run on every connection. A runtime that exceeds `MAX_CODE` (24576, the EIP-170 cap) fails the build. The image keeps a 4096-byte window per cached slot and refills it from the sealed store or a stable backing pointer.

## 4. Shared RAM

Sealing a slot at the guest's logical address is not oblivious. The external store, and the server if it is that store, would learn which words were touched. RAM is XOR shares plus a two-party distributed ORAM.

The first RAM is the Floram shape (Doerner and shelat, CCS 2017, eprint 2017/827). Each party already holds XOR shares of every word. A read or a write is a distributed point function that the party expands locally, then a linear scan of its own shares: a write XORs the expanded function into every word, a read combines the scan with a small stash. The scan touches every sealed slot, so the access pattern the store sees does not depend on the address. `O(n)` local work per access is acceptable because the guest runs rarely. `n` is a committed bound small enough that one scan can finish in a session.

`crates/mpc-ref` now has that DPF. `Floram::write` XORs each party's expansion into every word, `Floram::read` scans the array and a four-slot stash, and `Floram::refresh` folds the stash back with the same write. The older `floram_write` remains the clear-index scan the first baseline tested. The share layout is still one XOR share per word, so a later Duoram swap does not need a new on-disk format.

Duoram (Vadapalli, Henry, and Goldberg, USENIX Security 2023) is the later communication cut, not the first implementation. It keeps the same XOR-shared layout and the same `O(n)` local scan, and cuts communication from Floram's `O(m sqrt(n))` across `m` accesses to `O(m log n)`, with `O(1)` online words per access. Its two-party read uses single-server symmetric PIR. The on-disk share layout must not grow a Floram-only format that would block that swap. Floram's stash refresh stays. Duoram's three-party mode does not apply to this device-plus-server pair.

A handle plus ciphertext outside `MEM_BYTES` remains available for a blob that is not guest RAM. Guest RAM uses the ORAM shares. The pipe carries a bounded opening or a DPF key, not the memory array.

## 5. Pipe crate

Native attack surface on the device stays the byte pipe. The driver contract does sharing, Beaver multiplication, the DPF scan, and instruction dispatch. `evm-rt` does not. The pipe crate is `crates/evm-pipe`.

- `FnIo(user, req) -> i32` uses the same `0` / `1` / negative convention as the other host callbacks. The request is a direction, a session id, a pointer, and a length. The type lives in `crates/evm-pipe` so `evm-rt` does not depend on the pipe.
- The crate is `no_std`. It frames bytes and exposes poll-style `send` and `recv`. It does not depend on embassy, the interpreter, a radio, or the guest ISA. Firmware adapters sit outside it. The first adapter is a duplex buffer for QEMU. UART and a Pico W stack are later adapters. The ingress task owns the adapter.
- `evm-fw` is one image that wires the pool, the interpreter, and one adapter. Another firmware can link the pipe crate and a different adapter without that image.

## 6. Build library

`crates/evm-build` is the build path. It is a host library and a thin binary, `evm-build`. It is a workspace member and not a default member, so `cargo test` at the root still builds `bn254` and `evm-rt` on the firmware pin (Rust 1.100).

New contracts are compiled with [Solar](https://github.com/paradigmxyz/solar) (`solar-compiler` pinned at `=0.3.1`, `default-features = false`, feature `codegen`), as a library, behind the `solar` feature. Solar 0.3 is not feature-complete. Upstream says not to deploy its bytecode to production. The reason to use it here is the November 2026 release: checked Solidity, compiled through MIR, beat hand-written assembly on the Solady rewrite. Drivers and the generated library are checked Solidity with no `assembly` block. Carryless multiply and the DPF scan are Solidity loops of shifts and XORs. Existing fixture bytecode stays until a later rebuild. New contracts do not shell out to `solc`.

Solar's library API is not semver-stable, and its MSRV tracks current stable. The workspace pin is 1.100 (see `docs/plans/lean-proof-stack.md`, decision 5), so the `solar` feature builds on the workspace toolchain without a second toolchain.

```sh
cargo test -p evm-build --features solar
```

Without that feature, `compile_runtime` returns an error that names the feature. `pin_library` and a build from already-compiled runtimes do not need Solar.

Library shape:

- Input is a set of contracts. Each item has a name, an address tag, pin parameters, and either Solidity source or runtime bytes.
- The library writes `{Name}Pin.sol`. The guest bytes, the tag, the keccak pin of the guest, the irreducible, the RAM bound, and the triple-slot base are functions in that library. The contract imports it. The driver does not hardcode those values.
- With the `solar` feature, Solidity input is compiled to runtime bytecode (`CompilerOutput::BinRuntime`, EVM version Shanghai). The library then calls `merkle::build` and writes `ROOT.bin` plus one blob per contract. One call rebuilds any subset.
- It stops if Solar fails, if a runtime exceeds `MAX_CODE` (24576), if two items share a tag, or if the leaf count exceeds 16. A guest that does not fit is a failed build. The builder does not silently leave the guest outside the contract.
- It does not compile a network stack, take a server key, or generate triples.

Addresses use `fixtures::tagged`: byte 0 is `0xE1`, byte 1 is `0x7C`, byte 19 is the tag.

## 7. WIP Rust baselines

Two host crates exist so a later proof has something to extract. They do not claim equivalence.

- `crates/evm-ref`. A pointer-free opcode step. No raw pointers and no `extern` function pointers, so a later Hax run has a chance. Host tests cover `PUSH1`, `ADD`, `SUB`, `MUL`, `XOR`, `JUMPI`, and a pending `SLOAD`. `model_matches_thumb` returns `None`. Matching the step to `crates/evm-fw/asm/evm.S` waits on a Thumb or EVM model. None is finalized. The public ARM models are still the HOL4 Cortex-M0 and A-profile Sail. When a model for this Thumb subset or for the EVM appears, the tests adopt it instead of growing a private semantics.
- `crates/mpc-ref`. XOR shares, field and bitwise Beaver products, a Boyle-Gilboa-Ishai DPF, Floram read/write/stash, and an RV32IM step (`crates/mpc-ref/src/rv32.rs`) over those shares. Secret ADD uses a ripple of bitwise triples. Loads and stores scan the Floram RAM; a secret address is refused. `model_matches_evm` returns `None`. Sail RISC-V, including the Lean export used by xv6iris, is still the public model to adopt once this step stops moving. The baseline does not vendor Sail. `image_pin` is a host stand-in; Protocol.sol pins with keccak.

`libOTe` is not a dependency of either baseline.

## 8. Solidity driver

The device party is two contracts. `contracts/Protocol.sol` is the algebra. `contracts/Rv.sol` is the RV32 interpreter and calls Protocol for each Beaver triple and each opening. Call depth is the top-level interpreter, then Protocol, then the pipe sentinel. `evm-rt` still has no pipe or MPC code.

Protocol imports `ProtocolPin.sol`, which `evm-build` generates from `contracts/rv32-guest.bin` (one RV32 `xor`), tag 11, the field polynomial, a 4-word RAM bound, and triple-slot base 1. `pinned` returns the tag only when `keccak256` of those guest bytes equals the pin. Neither contract hardcodes those values.

Both runtimes are Solar `BinRuntime`, Shanghai, checked Solidity, no `assembly`. Protocol is 1219 bytes. Rv is 4708 bytes. The blobs are `fixtures/Protocol.bin` and `fixtures/Rv.bin`. They are not among the ten solc leaves, so `fixtures/ROOT.bin` is unchanged. The QEMU suite installs both under custom verification. A contract past the 4096-byte window stays paged: the interpreter refills the window, and an ahead-of-time stream in flash still carries the dispatch.

Protocol:

- `xorShare` is local. `openWord` sends this party's word (direction 1) and XORs it with the word it receives (direction 0).
- `beaverAnd` opens `x XOR a` and `y XOR b`, then folds `d AND e` into this share. The server share is never stored here.
- The pipe is native id 2, sentinel `FE 53 4E 54` plus that id. The native calls `evm_pipe::io_poll` on the firmware duplex. A missing frame reverts the call. The suite preloads the server masks, then checks the device frames.
- `fieldMul` is carryless multiply modulo the pin's polynomial. `scan` is the clear-index Floram write. `evalAt` and `dpfScan` are the depth-4 DPF. The mixer matches `mpc-ref`'s `prg`. The scan does not return early.

Rv keeps the running sum, carry, and bit index in its own storage. `begin` decodes one instruction. `feed` consumes one triple. An 8-word call cannot carry a multiply's triples, so a multiply is 1056 calls and an unsigned divide is 1088.

- XOR, LUI, AUIPC, and the immediate XOR/OR/AND/shifts finish in `begin`. A shift touches only this party's share. A secret shift amount is still not a circuit.
- ADD, SUB, SLT, SLTU, AND, OR, MUL, DIVU, REMU, DIV, and REM run to completion. Each secret op always walks all 32 bits. `slt` returns a share and does not open it.
- Signed DIV and REM are the unsigned restoring loop plus an absolute-value prefix: two conditional negations, a zero test, the 1088-triple loop, two more conditional negations, and two muxes. That is 1253 triples. Division by zero yields a quotient of all-ones and the original dividend as the remainder.
- JAL, JALR, and every branch open the destination. An ordered branch opens the one-bit predicate and then the chosen target. Equality branches open `rs1 XOR rs2` and then the target.
- LW and SW of a public address call `Protocol.scan` on four RAM words. The index is `(address + displacement) & 3`. The scan xors the payload into that word and visits every word. A secret address is opened only far enough to see that the other party's share is nonzero, and then the instruction reverts. An oblivious address circuit is a separate change.

`model_matches_evm` stays `None`.

## 9. What this document leaves undone

Fibers and `PSP` switching. Native OT in the firmware. TFHE-rs, Concrete, OpenFHE, and SEAL linked into the image. Duoram as the first RAM. Bumping the firmware toolchain for Solar's sake. A finished equivalence proof. Secret barrel shifts. An oblivious address for LW and SW. The yield, the duplex pipe, the DPF, Floram's stash, the RV32IM Rust guest, the two-contract device driver, signed DIV and REM, and public-address loads and stores are in the tree. Direct threading, spilled memory, and the spec harnesses are in the tree as well: one opcode source emits the byte loop and `evm_next`, fixtures carry a flash stream plus `keccak(original)`, and `tests/specs/` drives both the in-image runner and `crates/evm-drive`.
