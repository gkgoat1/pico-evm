# RP2040 EVM

A small Ethereum Virtual Machine for the RP2040 (Cortex-M0+, Thumb-1). Solidity is the program format: the interpreter has no gas meter, and a call that would exceed a fixed memory cap halts. Chain-level concerns (blocks, consensus, a second emulator nested inside this one) stay above this layer.

The opcode interpreter is ARM Thumb assembly so it can be proved later. Keccak, the Merkle code check, storage encryption, the Ethereum precompiles, and the firmware that drives the interpreter are Rust.

## Layout

| Path | Role |
| --- | --- |
| `crates/evm-fw/asm/evm.S` | Interpreter loop, opcode dispatch, calls, memory, stack |
| `crates/evm-fw/asm/arith.S` | 256-bit arithmetic used by the interpreter |
| `crates/evm-rt` | Host: ABI, keccak, Merkle proofs, storage, precompiles, the machine |
| `crates/bn254` | BN254 field arithmetic for the alt-bn128 precompiles, built for Thumb |
| `crates/evm-fw` | Firmware image. On the device it runs the suite; on the host it is a stub |
| `crates/evm-pipe` | Session frames, a duplex buffer, and the ingress queue |
| `crates/evm-build` | Host builder. Writes a Solidity pin library and, with Solar, runtime bytecode |
| `crates/evm-drive` | Host driver for a `--features prod` image. Loads one spec and its proofs |
| `crates/evm-ref` | WIP pointer-free opcode step. Not claimed equivalent to the assembly |
| `crates/mpc-ref` | WIP XOR-share and RV32IM step. Not claimed equivalent to the EVM |
| `contracts/` | Solidity fixtures (runtime bytecode only, no constructors) |
| `fixtures/` | Compiled runtime blobs and the Merkle root the firmware embeds |
| `link/rp2040.x` | Flash and RAM map for a real RP2040 |
| `crates/evm-fw/memory.x` | Map used by the QEMU image (flash at address 0) |

## Execution

`evm_exec` is the only assembly entry. It walks bytecode, and the Rust host is called only for storage, keccak, logs, block context, and `CALL` / `STATICCALL` / `DELEGATECALL`. `CREATE`, `CREATE2`, and `CALLCODE` are invalid. There is no self-modifying code.

`msg.sender` is the caller of the frame. A normal call sets the child's caller to the parent's address. `DELEGATECALL` keeps the parent's address, caller, value, and storage, and only swaps the code. `tx.origin` is the account that started the top-level call. `SELFDESTRUCT` stops successfully and does not move ether.

Calls into other contracts are lazy. The host asks an external fetch callback for the code and a proof, then checks them before the child runs. A failed check inside a call makes that call return failure. It does not halt the caller. A failed check of the top-level target is `BadCode`.

Three verification modes:

- **Merkle.** The leaf is `keccak(0x01 ‖ address ‖ code_len_be_u32 ‖ keccak(code))`. Internal nodes are `keccak(0x02 ‖ left ‖ right)`. The 32-byte root is compiled into the firmware. Changing the accepted set means rebuilding and reflashing that root.
- **Custom.** A firmware function `(address, code, proof) -> bool`.
- **Both.** The Merkle check and the custom function must both accept.

Addresses `0x01` through `0x09` are the Ethereum precompiles (ecrecover, SHA-256, RIPEMD-160, identity, modexp, ecAdd, ecMul, ecPairing, blake2f). They are not fetched and not proved. Address `0x0a` (the KZG point-evaluation precompile) is recognized and the call fails; this image has no trusted setup. High-s signatures are accepted by ecrecover, matching the precompile rather than the transaction-signature rule.

A sentinel is code that begins with `FE 53 4E 54` (`INVALID`, then the ASCII bytes `SNT`) and a 4-byte big-endian native id. It still has to pass Merkle or custom verification, and the id has to be on a firmware allowlist. Anything else that starts with `0xFE` is an invalid opcode, not a native call.

## Storage

Account storage is a sparse map. The external store never sees the account or the slot. It sees `keccak("evm.slot.v1" ‖ address ‖ slot)` and a record:

- no device key: `0x00 ‖ plaintext` (33 bytes)
- 32-byte device key: `0x01 ‖ nonce ‖ ciphertext ‖ tag` (ChaCha20-Poly1305, 61 bytes). The nonce is the first 12 bytes of the map key, and the additional data is the address and the slot.

The key, when one is set, stays in the firmware. A 24-entry cache holds plaintext for hot loads and stores. Writes go through to the external store. The first write at each call depth is journaled so a revert can reseal the previous value. The cache is for a single writer and is not coherent across reboots; the external record is.

EVM memory past the 8192-byte window and contract bytes past the 4096-byte window use the same cipher, under the key prefixes `evm.mem.v1` and `evm.code.v1`. Those keys are not contract storage slots. A missing device key keeps the plaintext tag `0x00`. A revert rolls spilled pages back through the journal. The in-image store is too small for a full 24KB tail; the host callback is the backing file.

## Limits

These replace gas. Exceeding one halts the call that hit it.

| Cap | Value |
| --- | --- |
| Call depth | 4 |
| Stack | 128 words |
| Memory | 65536 bytes logical, 8192 resident per frame |
| Code | 24576 bytes logical (EIP-170), 4096 resident per cached slot |
| Return buffer | 2048 bytes, split in half when a frame makes a nested call |
| Cached storage slots | 24 |
| Code-cache slots | 6 |
| Logs | 8, 128 bytes of data each |

## Threat model

The trust anchor is the Merkle root in the firmware image. The fetch callback and the storage callback are untrusted: a proof has to bind the address into the leaf, and a storage record has to open under the device key before it becomes an EVM word. A custom verifier is an explicit policy, not a shortcut around the root, unless the mode is Custom on its own.

The assembly interpreter is the boundary a later proof would cover: one entry, host calls only at the opcodes that need them, no self-modifying code. **It has not been formally proved.** The QEMU suite and the host tests are the evidence that exists today.

Precompiles and ChaCha20-Poly1305 are not written to be constant-time. Do not treat this image as a side-channel-resistant signer.

The oracle and storage callbacks must not re-enter the interpreter. Only the internal call path does.

## Build and test

Host tools: Rust 1.85 (the toolchain file pins it and the `thumbv6m-none-eabi` target), `arm-none-eabi-gcc` (the assembly is built with `-mcpu=cortex-m0plus -mthumb`, so Thumb-2 is an assemble error), and `qemu-system-arm`.

Host tests (keccak, Merkle, storage encryption, precompiles, word arithmetic):

```sh
cargo test -p evm-rt --test host
```

The device suite under QEMU (MPS2 AN385). The CPU flag is `cortex-m3` because that machine does not model an M0+; the image is still assembled as Thumb-1.

```sh
scripts/qemu.sh
```

The same command is `cargo run --release -p evm-fw --target thumbv6m-none-eabi`. The runner is in `.cargo/config.toml` and is scoped to the thumb target, so `cargo test` on the host is unaffected. A passing run prints `ok` and exits 0. It checks the ABI, the opcode suite (including the MPC driver: pin, XOR, a Beaver open over the pipe, field multiply, and a DPF scan), the specs under `tests/specs/`, then the Solidity fixtures: counter, `msg.sender`, a forwarded staticcall, delegatecall, a static-call guard, value transfer, arithmetic revert, a native sentinel, a tampered proof, and custom verification.

`tests/specs/` names the blobs, the call, and the expected result. The in-image runner installs one spec at a time. `crates/evm-drive` is the host driver for a firmware image built with `--features prod`: that image has the real caps and does not contain the suite. The driver writes the spec and its proofs, and QEMU semihosting is how the image reads them.

```sh
cargo build --release -p evm-fw --features prod --target thumbv6m-none-eabi
cargo run -p evm-drive -- tests/specs/counter.spec target/thumbv6m-none-eabi/release/evm-fw
```

`link/rp2040.x` is the real-device map (flash at `0x10000000`, 264K RAM). The image this repo runs is the QEMU one, linked at address 0 via `crates/evm-fw/memory.x`. Neither image includes the RP2040 boot2 stage.

The fixtures already in the tree were compiled with solc 0.8.28 (Shanghai, optimizer on, runtime bytecode only). Regenerating that root is:

```sh
cargo run -p evm-rt --example mkroot
```

New contracts go through `crates/evm-build`. It writes a Solidity library that hardcodes the guest bytes, the address tag, and the field parameters, then (with the `solar` feature, on a host toolchain newer than 1.85) compiles with Solar and writes `ROOT.bin`. The firmware embeds `fixtures/ROOT.bin` and refuses to boot if `fixture_root()` does not match it.

## Plan

[docs/plans/state-machine-and-mpc.md](docs/plans/state-machine-and-mpc.md) is the accepted direction. The interpreter can park on a host call and resume (`ST_PENDING`). The QEMU suite includes a parked `SLOAD` that the firmware fills from the in-image store, including one inside a nested `CALL`. `crates/evm-pipe` frames session bytes; the image ingress reads them and does not enter the interpreter. `contracts/Protocol.sol` is the device algebra (keccak pin, `GF(2^256)`, DPF scan, one Beaver product per call through native id 2). `contracts/Rv.sol` is the RV32 interpreter layered on that contract: secret add, multiply, unsigned and signed divide, and public-address loads and stores through Protocol's Floram scan. A secret address is refused. Jump destinations are opened and `slt` stays a share. The byte loop and the direct-threaded `NEXT` core are generated from one opcode table; fixtures are ahead-of-time translated into flash streams with a stored keccak. `crates/mpc-ref` steps an RV32IM guest on XOR shares, with Floram as the RAM. Equivalence hooks still return `None`. RISC-V already has a public Sail model. Adopting it waits until the guest in this repo stops moving.

## Sketches

`docs/sketches/` is the research those decisions came from. The plan wins where a sketch still talks about a fiber, on-device FHE, or `solc` as the way to build a contract.
