# Native integrations

The build path is `crates/evm-build`, not `solc` and not an xtask. The accepted direction, including Solar and the generated pin library, is [docs/plans/state-machine-and-mpc.md](../plans/state-machine-and-mpc.md). The `evm-rt` library surface below is still accurate. The skill steps are still the way to add a sentinel. The old `solc` build-script sketch is withdrawn.

## Library shape

`evm-rt` is `#![no_std]`. A downstream crate depends on it the way `evm-fw` does (`evm-rt = { path = "..." }`) and stays `no_std` on the device. The machine surface a caller uses is `Machine::new`, `set_mode`, `set_key`, `register_native`, `credit`, `transact`, the public `fault` field, and `log_count`. `set_block` and `set_trace` are also on `Machine`, for the block context and a program-counter hook.

`Machine::new` takes an `ExecPool` pointer, a `CodeArena` pointer, a `FetchFn`, a `StorageReadFn`, a `StorageWriteFn`, a `*mut c_void` user pointer, and the 32-byte Merkle root. `transact(caller, to, value, input, is_static)` returns an `Outcome` (`status`, a `RET_BYTES` buffer, `output_len`).

The downstream crate supplies the host policy:

- **Fetch.** `FetchFn` is `extern "C"`. Return `0` after writing the code, the proof, and both lengths. Return `1` for an empty account (`Resolve::Empty`: success, empty output). Any other return, a code length above `MAX_CODE` (4096), or a proof longer than `MAX_PROOF`, sets `Fault::Resource` and resolves as bad code. The callback sees the 20-byte address. It returns the bytecode and the Merkle proof the machine will check.
- **Storage.** `StorageReadFn` and `StorageWriteFn` see the map key from `storage::map_key` (keccak of the domain string, the address, and the slot). A read that returns `1` is a missing key and loads as the zero word. Any other non-zero return fails the host operation. A write that returns non-zero fails the store.
- **Key.** `set_key(None)` seals records as `0x00 ‖ plaintext`. `set_key(Some(key))` with a 32-byte key seals them with ChaCha20-Poly1305. The key stays with the machine.
- **Natives.** `register_native(id, func)` fills `NATIVE_SLOTS` (8). A free slot, or a slot that already holds the same id, is taken and the call returns `true`. The same id replaces the function. A new id when all eight slots are used returns `false`. Registration happens before the `transact` that should reach that id. `classify` reads the allowlist at fetch time.
- **Root.** The 32 bytes in `fixtures/ROOT.bin`. `merkle::verify` hashes the fetched blob against this root unless the mode is custom-only.

These pieces stay in the firmware image (`crates/evm-fw`):

- **Pools.** `ExecPool` and `CodeArena` are statics. Boot zeroes them and passes the pointers to `Machine::new`. The code cache has `CODE_SLOTS` (6) entries. `evm-rt` holds the pointers and does the cache updates; the bytes live in the image.
- **Heap.** On the thumb image, `embedded_alloc::LlffHeap` sits on a 64 KiB static, initialized before `boot`. `evm-rt` does its work from fixed buffers.
- **Semihosting.** `hprintln` and `debug::exit` are how `scripts/qemu.sh` sees the suite. They belong to the firmware binary.
- **Interpreter.** `evm_exec` is declared for `target_arch = "arm"`. `crates/evm-fw/build.rs` assembles `asm/evm.S` and `asm/arith.S` with `arm-none-eabi-gcc` (`-mcpu=cortex-m0plus -mthumb`) when `TARGET` starts with `thumb`, and returns immediately otherwise. On any other architecture `run_bytecode` returns `Status::Halt(0xEE)`.
- **Root check.** Boot compares `fixtures::fixture_root()` with the included `ROOT.bin` and refuses to start on a mismatch.

Host tests (`cargo test -p evm-rt --test host`) are 64-bit. The `repr(C)` comments in `abi.rs` (`EvmFrame`, `EvmHost`, `EvmCallRequest`, `EvmQuery`, `EvmLogRequest`) are Thumb offsets and assume a 4-byte pointer. Those offsets differ on a 64-bit host, and the host tests leave them unchecked. The thumb image checks them in `check_abi`: the stamp is `0x4556_4D31`, and the table must match `thumb_frame_offsets()`. A downstream crate uses the same split. Host tests can cover keccak, Merkle proofs, sealed storage, precompiles, words, and native functions. The offset check and real bytecode execution run on the device through `scripts/qemu.sh`.

## Native contract convention

A native call is a code blob. The first four bytes are `SENTINEL_PREFIX` in `limits.rs`: `FE 53 4E 54` (`INVALID`, then ASCII `S`, `N`, `T`). The next four bytes are a big-endian `u32` id. `classify` in `machine.rs` accepts the blob when `code.len() >= 8`, the prefix matches, and the id is already on the allowlist. Bytes after the eighth, if any, stay part of the blob the Merkle leaf commits to. Dispatch uses the id.

The function runs only after that gate. `resolve` calls `verify` on the address, the full blob, and the proof, and only then calls `classify`. `VerifyMode::Merkle` checks the in-firmware root. `VerifyMode::Custom` runs the hook passed to `set_mode`. `VerifyMode::Both` requires both. A failed check sets `Fault::BadProof` and never enters the native function. An id missing from the allowlist sets `Fault::BadSentinel`. A top-level failure of either kind is `Status::BadCode`. When the failing frame is nested (`level > 0`), `exec` rewrites `Status::BadCode` to `Status::Revert`, and the parent frame continues.

The function type that exists today:

```rust
fn native_add(ctx: &NativeCtx, out: &mut [u8]) -> Result<usize, ()>
```

`NativeCtx` holds `caller: &[u8; 20]`, `address: &[u8; 20]`, `value: &[u8; 32]`, `input: &[u8]`, and `is_static: bool`. `run_native` copies `input` into a 2048-byte buffer. A longer input is `Status::Halt(ST_OOM)`. The function writes return data into `out` and returns `Ok(len)` with `len` at most `out.len()`. `Ok(len)` becomes `Status::Success` with that length. `Err(())` becomes `Status::Revert` with an empty output, and the journal at that depth rolls back. The caller keeps running. Parsing failures take this `Err(())` path.

The only native in the tree is id 1. `native_add` in `crates/evm-fw/src/main.rs` requires 64 input bytes and 32 output bytes, adds the words at offsets 0 and 32 with `word::add`, copies the sum into `out`, and returns `Ok(32)`. Its leaf is `SENTINEL_ADD` (`FE 53 4E 54 00 00 00 01`) at `fixtures::tagged(10)`. That call has no function selector. `sol_sentinel` feeds it two raw words.

A Solidity-shaped native is a proposed convention on top of the same `NativeFn`. Calldata follows the contract ABI rules that `keccak::selector` and `keccak::calldata` already implement for static calls:

- The selector is the first four bytes of keccak of the canonical signature. The signature has no spaces and no argument names (`add(uint256,uint256)`). `keccak::selector` returns those four bytes.
- Static arguments sit on a 32-byte stride. Argument `i` starts at byte `4 + 32 * i`.
- An `address` is a 32-byte word: 12 zero bytes, then the 20 address bytes. `word::address_word` builds that word. `word::low_address` copies bytes 12..32 into a 20-byte address.
- A `uint256` is the whole word. A `bool` is a word whose last byte is 0 or 1.
- A dynamic argument (`bytes`, `string`, a dynamic array) stores a 32-byte offset in the head. The offset counts bytes from the start of the argument block (the first byte after the selector) and points at a length word, then the data, padded to a multiple of 32. In return data the offset counts from the first return byte. `keccak::calldata` writes a selector plus at most eight static words into a fixed buffer. Dynamic offsets are outside that encoder.
- Return data uses the same words and has no selector. The native produces it by filling `out` and returning `Ok(len)`.

Proposed addition, absent from `evm-rt` today: a small `no_std` decoder beside `keccak::calldata`.

```rust
/// Proposed. Match `input[..4]` to `keccak::selector(sig)`.
/// Copy static word `index` from byte `4 + 32 * index`.
/// `Err(())` if the selector differs or the word is past the end of `input`.
fn abi_word(input: &[u8], sig: &str, index: usize) -> Result<[u8; 32], ()>;
```

A native would call `abi_word`, and for an address word would require the first 12 bytes to be zero before using `word::low_address`. Any of those failures returns `Err(())` from the `NativeFn`. That is a revert of this frame. It leaves the caller running. A reader for dynamic offsets can wait until a native actually takes `bytes`, `string`, or an array.

## Build library

`crates/evm-build` is the builder. It is a host library, not a `build.rs` on `evm-rt` and not `solc`. The firmware `build.rs` stays the Thumb assembler.

`cargo run -p evm-rt --example mkroot` still rewrites `fixtures/ROOT.bin` from the hand-written `fixtures::all` leaves. Those ten blobs were compiled offline with solc 0.8.28. New sets go through `evm-build`:

1. Each item has a name, an address tag, pin parameters, and either Solidity source or runtime bytes. Duplicate tags and more than 16 leaves stop the build.
2. The library writes `{Name}Pin.sol`. Guest bytes, tag, keccak pin, irreducible, RAM bound, and triple-slot base are functions in that library. The contract imports it. There is no `assembly` block.
3. Solidity is compiled with Solar (`solar-compiler` =0.3.1, feature `codegen`) when `evm-build` is built with `--features solar` on a host toolchain newer than the firmware pin. A `.bin` item is copied.
4. Addresses use `tagged`. `merkle::build` runs on the runtimes. The builder writes `ROOT.bin` and one blob per name, and it does not write `ROOT.bin` if a runtime exceeds `MAX_CODE` (4096).

The existing `fixtures::all` table is still hand-written. `evm-build` does not generate `native_ids.rs`. A sentinel leaf is still an 8-byte blob a caller can pass as runtime bytes.

## Skill sketch

You are adding or changing a native integration in this repository. Read the code, then edit. Keep the change inside the sentinel rules below.

1. Read the sentinel rules. `SENTINEL_PREFIX` and `NATIVE_SLOTS` are in `crates/evm-rt/src/limits.rs`. `classify`, `register_native`, `run_native`, and `NativeCtx` are in `crates/evm-rt/src/machine.rs`. The blob is at least eight bytes. The first four are `FE 53 4E 54`. The next four are the big-endian id. `verify` accepts the whole blob before `classify` looks at the id. The id has to be registered. The table holds eight entries. The existing sample is `native_add`, `register_native(1, native_add)` in `boot`, and `SENTINEL_ADD` in `crates/evm-rt/src/fixtures.rs`.
2. Add a native function with the existing signature `fn(&NativeCtx, &mut [u8]) -> Result<usize, ()>`. Read `ctx.input`. Write the return bytes into `out`. Return `Ok(len)` with `len <= out.len()`. Return `Err(())` when the buffer is short or an argument is unacceptable. That error becomes `Status::Revert`, and the caller keeps running. For a Solidity-shaped native, take the selector from `keccak::selector` and read words at a 32-byte stride. `keccak::calldata` is what the firmware suite uses to build static calls such as `add(uint256,uint256)`.
3. Register it with `register_native(id, func)` before any `transact` that should hit that id. `boot` does this for id 1. A `false` return means the eight slots are full of other ids.
4. Add a fixture. Extend `fixtures::all` with a `Fix` whose `code` is the sentinel bytes (see `SENTINEL_ADD`) and whose address is `tagged(n)` for a free tag. If the native is Solidity-shaped, add a case beside `sol_sentinel` in `crates/evm-fw/src/main.rs`: build the input with `calldata`, call `transact`, and check the `Outcome` with `expect_word` or `expect_status`.
5. Rerun `cargo run -p evm-rt --example mkroot`. It rewrites `fixtures/ROOT.bin`. The firmware includes that file and refuses to boot when `fixture_root()` differs.
6. Rerun `cargo test -p evm-rt --test host` and `scripts/qemu.sh`. The host tests exercise the Rust host on 64-bit pointers. The Thumb offset check, the opcode suite, the Solidity fixtures, and the native sentinel run under QEMU. A passing QEMU run prints `ok` and exits 0.

Fetch callbacks must not re-enter `evm_exec`. The storage callbacks are under the same rule. `transact` is the top-level entry and sets `depth` back to 0. The call path the machine supports is the internal one: the interpreter invokes `ffi_call`, and `ffi_call` calls `exec`. Fetch runs from `resolve` while `depth` is already raised and while `active` still points at the parent frame. A callback that calls `evm_exec` or `transact` from there crosses that boundary. The callback looks up code or reads and writes a storage record, and then it returns.

## Milestones

Optional ideas, in an order a later agent could take up one at a time:

1. A second native beside id 1 that checks a selector and reads static words, with a sentinel leaf, a `mkroot` rebuild, and a QEMU expectation next to `sol_sentinel`.
2. The proposed `abi_word` helper in `evm-rt`, with a host test beside the existing selector test in `crates/evm-rt/tests/host.rs`.
3. Withdrawn. The builder is `crates/evm-build`. It stops on a Solar failure, a blob over 4096 bytes, a duplicate tag, or more than 16 leaves. It does not shell out to `solc`.
4. A dynamic-offset reader, once a native takes `bytes`, `string`, or an array.
5. A downstream `no_std` crate that supplies fetch, storage, the optional key, and the native table, and that links `evm-rt`. Pools, the heap, and semihosting stay in the firmware. Host tests of that crate stay on the paths that run with the host `Halt(0xEE)` bytecode stub.
