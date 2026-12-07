# Cryptography plugins

The accepted path is the MPC guest in [docs/plans/state-machine-and-mpc.md](../plans/state-machine-and-mpc.md): XOR shares, Beaver triples over `GF(2^256)`, and a pinned RV32IM program. FHE stays out of the image. A committed FHE bootstrap is a guest the nested machine can run, not a crate the firmware links. The plugin table below is not how MPC is dispatched.

Research date: 7 December 2026. Figures below are copied from the named sources or added up from constants in this tree. Nothing here was timed on a device, and `cargo` was not run.

## What the tree does today

`precompiles::run` in `crates/evm-rt/src/precompiles.rs` is a match on a precompile id. `Machine::run_precompile` calls that function and maps `PreResult::Ok(n)` to a successful call of length `n`, and `PreResult::Fail` to a revert. Addresses `0x01` through `0x0a` are recognized by `precompiles::id_of` and are never fetched or Merkle-checked. Ids 1 through 9 are ecrecover, SHA-256, RIPEMD-160, identity, modexp, ecAdd, ecMul, ecPairing, and blake2f. Id 10 falls through the match and returns `PreResult::Fail`.

A native call is bytecode that starts with `FE 53 4E 54` (`limits::SENTINEL_PREFIX`) and a 4-byte big-endian id. `classify` accepts it when that id is already in the native table. The code still has to pass Merkle or custom verification. `Machine::register_native` writes a `NativeFn` into one of `NATIVE_SLOTS` (8) entries. `run_native` looks the function up and maps `Ok(n)` to success and `Err(())` to a revert.

`NativeFn` is `fn(&NativeCtx, &mut [u8]) -> Result<usize, ()>`. The precompile function is `fn(id, input, out) -> PreResult`. Both are plain function pointers. The machine has no trait object and no plugin table.

Storage sealing is separate from both dispatchers. `storage::seal` and `storage::open` call `chacha20poly1305` 0.10 (`default-features = false`) with a 32-byte device key, a 12-byte nonce taken from the map key, and 52 bytes of additional data. The on-wire record is version `0x01`. The firmware heap in `crates/evm-fw/src/main.rs` is a 64 KiB `LlffHeap`. The README sizes the real device at 264 KiB of RAM, Cortex-M0+, `thumbv6m-none-eabi`.

The static `ExecPool` implied by `limits.rs` is 8192×4 + 4096×4 + 2048×4 + 384×4 + 192×4 + 512×4 = 61696 bytes, and the code arena is 4096×6 = 24576 bytes. Together with the 65536-byte heap that is about 148 KiB of named statics, before `Machine`, call stacks, and the allocator's own overhead. That sum is arithmetic over the constants. A linker map was not produced for this sketch.

## 1. Plugin boundary (proposal)

The proposal keeps the two dispatch sites that already exist and adds a table the firmware fills at boot. `precompiles::run` stays the function used when the table has no row for that id.

```rust
/// Proposal only. Not in the tree.
///
/// `PreResult` is already the right return for both dispatchers:
/// `Ok(0)` is a successful empty return (ecrecover's bad-input result),
/// and `Fail` is a revert (an invalid curve point, a bad blake2f input).
pub type CryptoFn = fn(input: &[u8], out: &mut [u8]) -> PreResult;

pub struct CryptoRow {
    /// Hard-coded precompile id, 1..=10. `None` means sentinel-only.
    pub precompile_id: Option<u8>,
    /// Allowlisted sentinel id. `None` means precompile-only.
    pub native_id: Option<u32>,
    pub run: CryptoFn,
}

impl Machine {
    /// Install one row. A precompile id overwrites that slot in a
    /// 10-entry table. A native id goes through `register_native`
    /// and therefore consumes one of the 8 native slots.
    pub fn install_crypto(&mut self, row: CryptoRow) -> bool {
        unimplemented!()
    }
}
```

`run_precompile` would look up `precompile_id` and, on a hit, call the installed function. On a miss it would call `precompiles::run`, which is today's match. `run_native` would keep looking up `NativeFn`. `install_crypto` would register an adapter that turns `PreResult::Ok(n)` into `Ok(n)` and `PreResult::Fail` into `Err(())`. That preserves both of the outcomes the two callers already produce, including a successful empty ecrecover.

A trait is a reasonable shape for one implementation, and a poor shape for the machine to store. The machine already stores function pointers (`NativeFn`, `CustomVerify`, `FetchFn`). A `dyn CryptoPlugin` would need a lifetime or the heap. The table above is the thing the firmware installs. A unit struct with a `run` function can sit behind the pointer:

```rust
/// Proposal only. Implemented by a firmware module, then installed
/// as a `CryptoRow`. The machine never stores this trait.
pub trait CryptoPlugin {
    const PRECOMPILE_ID: Option<u8>;
    const NATIVE_ID: Option<u32>;
    fn run(input: &[u8], out: &mut [u8]) -> PreResult;
}
```

Trust follows the path that already exists. A precompile address is hard-coded, so a swapped precompile is firmware, in the same trust position as `precompiles::run`. A sentinel still has to pass Merkle or custom verification, and the id still has to be on the allowlist. Installing the row is what puts the id on that allowlist. The Merkle root in the image remains the check on which bytecode may name the id.

Storage sealing does not go through either dispatcher. A third pointer, on `seal` and `open`, is the matching extension if the AEAD implementation is swapped. The record version byte stays part of that contract. A replacement that still implements ChaCha20-Poly1305 with the same nonce and additional data can keep writing version `0x01`. A different algorithm takes a new version byte, and `open` keeps accepting `0x01` with the current function so existing records still unseal.

## 2. Constant time

The secret this image holds is the 32-byte device storage key, when one is set. ecrecover's inputs are the hash, `v`, `r`, and `s` supplied by the caller. The signing key that produced that signature is not on the device. The recovered address is public. A later signature the device itself creates would be a second secret, and that scalar would need the same care as the storage key.

The README already says the precompiles and ChaCha20-Poly1305 in this image are not written to be constant-time, and that the image is not a side-channel-resistant signer. A plugin that calls a crate whose authors aimed at constant time does not by itself retire that sentence. It is the place a later agent would read the generated Thumb and then, if the measurement supports it, revise the README.

What the crates say, as of this research:

- `subtle` (docs.rs current text, crate version line `2.6`) is a best-effort constant-time toolkit. `Choice`, `ConstantTimeEq`, `ConditionallySelectable`, and `CtOption` are implemented with bitwise operations. The crate says those should run in constant time when the bitwise operations themselves are constant-time and the compiler does not turn them back into a branch. It hides the `u8` inside `Choice` behind a volatile read to make that rewrite harder. The crate's own warning is that side channels are a property of the software together with the hardware. `debug_assert` checks in this crate branch on secrets; those checks are compiled out of release builds, and the crate says it is meant to be used in release mode. `ctutils` is a newer RustCrypto experiment with `cmov`/`csel` on some architectures and a portable fallback. Its docs say to keep using `subtle` for now. RUSTSEC-2026-0385 covers `ctutils` before 0.4.4 (non-constant-time masks, and `u128` comparisons that branched on 32-bit targets).

- `chacha20poly1305` 0.11.0's README says every implementation in the crate is designed to execute in constant time, either through AVX2 on x86 or through a portable implementation that is constant-time on processors whose multiplication is constant-time. It says the crate is unsuitable where multiplication short-circuits on multiply-by-zero or multiply-by-one, and it names certain 32-bit PowerPC CPUs and some non-ARM microcontrollers as examples. An NCC Group review in 2020 (of an older revision) describes the Poly1305 final reduction and the tag compare, via `subtle`, as constant-time. This tree pins 0.10 and calls `encrypt_in_place_detached`, which needs no allocator. The 0.11 README is the one opened for this sketch.

- `k256` 0.13.4 (the line this tree pins) and 0.14.0 use the same security note. Secret-dependent secp256k1 operations are designed to run in constant time, using `subtle` and constant-time formulas. The `arithmetic` feature, which this tree enables, provides scalar multiplication with that goal. The same early-out-multiply caveat is stated. The crate has an NCC Group audit; the README says the two high-severity findings were corrected. The field arithmetic is handwritten. RustCrypto removed the `fiat-crypto` dependency from `k256` in 2020 (elliptic-curves PR 59). Maintainers later described that choice as a performance trade against the generated code.

- `p256` 0.14.0's README says secret-dependent operations are designed to run in constant time using `subtle` and constant-time formulas, and that the generated assembly has not been thoroughly assessed for constant time on common CPUs. It also says the arithmetic has not been independently audited. The 0.14 field module is `primefield` plus `field32.rs` / `field64.rs`, selected by word size. The 32-bit file is a specialized Montgomery reduction (its header is "32-bit secp256r1 field element algorithms"); it is not labeled as fiat-crypto output. `p256` 0.13.2 already picked `field32.rs` when `target_pointer_width = "32"`, and that file is the same kind of handwritten Montgomery code. This tree does not depend on `p256`. It is the natural crate if a later plugin signs on NIST P-256.

- `sha2` 0.11.3's README lists backends and says every target outside aarch64, x86, LoongArch64, and `wasm32` with `simd128` uses the portable `soft` backend. `thumbv6m-none-eabi` is in that last set, so a current `sha2` would compile the soft implementation there. The README does not claim that backend is constant-time. This tree pins `sha2` 0.10, which predates that backend switch. Precompile 2 hashes caller-supplied bytes. The storage key does not pass through it.

- `sha3`'s current README describes Keccak and SHA-3 and does not claim constant-time execution. This tree uses `sha3` 0.10's `Keccak256` for Merkle leaves and for storage map keys. A different crate, `tc_keccak`, does say in its own docs that its digests are constant-time because the permutation is XOR, AND, OR, NOT, and fixed rotations, with time depending on input and output length. That sentence is a claim `tc_keccak` makes. The `sha3` README does not make it.

- The `fiat-crypto` crate publishes generated Rust for the fields this device might sign with: `secp256k1_montgomery_32` and `p256_32` (and the 64-bit twins). The module headers say the code is autogenerated Montgomery arithmetic and state the input bounds. They do not themselves use the words "constant time." The 2019 fiat-crypto paper says the generated code follows ordinary constant-time coding practice, and that it is free of timing leaks when the compiler and the processor implement the primitive word operations in input-independent time. A 2021 paper on the field inversion notes that there is no formal constant-time proof, only straight-line code. `k256` and current `p256` do not call these modules. They are available as a field backend a signing plugin could link, at the 32-bit width that matches this CPU. The generated `mulx_u32` returns a double-width product.

- The vendored `bn254` crate is paritytech/bn-style arithmetic. `U256` is `[u128; 2]`. There is no fiat-crypto header in it. On `thumbv6m`, `u128` arithmetic is a compiler helper. Those operations are used for the public ecAdd, ecMul, and ecPairing inputs.

The RP2040 datasheet (section 2.4) configures a fast multiplier and lists `MULS` as 1 cycle for a 32×32→32 product. That is a fixed latency for the low half, which is a different machine from the early-out multipliers the RustCrypto notes name. The Cortex-M0+ has no `UMULL`, so a 64-bit product is not that one-cycle instruction. Poly1305 and the fiat `mulx_u32` both need a double-width product. This sketch did not inspect the compiler-rt helper that rustc emits for that product, and it does not claim the helper is constant-time.

Recommendation. Keep the storage AEAD on `chacha20poly1305` with `default-features = false`, the in-place detached API, and a release build so `subtle`'s debug asserts are absent. Any compare the firmware adds around the key or the tag goes through `subtle::ConstantTimeEq`. A signature the device creates later goes through `k256` (or `p256` if the curve is NIST P-256), with the secret scalar in that crate's arithmetic, `default-features = false`, and no `getrandom` feature unless a device RNG is actually wired. The 32-bit fiat modules are the alternative field backend if a later agent wants generated straight-line field code; they still depend on a constant-time widening multiply. `arith.S` is the wrong code for either secret.

`evm_u256_divmod` in `crates/evm-fw/asm/arith.S` walks all 256 bits, and it skips the restoring subtract when the running remainder compares below the divisor. A zero divisor returns before that loop. The branch depends on the integer. That is the right implementation for the public EVM opcodes `DIV`, `SDIV`, `MOD`, `SMOD`, `ADDMOD`, and `MULMOD`. It must not be reused for a secret scalar, a storage key, or a field element that is derived from one.

Building for this target. The crates above are `no_std`, and this tree already depends on `k256` 0.13, `sha2` 0.10, `sha3` 0.10, `ripemd` 0.1, and `chacha20poly1305` 0.10 with `default-features = false`, on a firmware target of `thumbv6m-none-eabi`. That is evidence the authors of this tree expect those versions to link. It is not a fresh compile from this sketch. No RustCrypto CI entry named `thumbv6m` turned up in the search. Turning on default features pulls `std` or `getrandom` and will fail to link here. An old `chacha20poly1305` 0.3 accidentally required `alloc` on bare metal; that was fixed in 2020, and 0.10 is well after the fix. The in-place API is the one that stays off the 64 KiB heap.

## 3. Hardware offload

The RP2350 datasheet (build noted in the copy opened here as 1 October 2026) lists a hardware SHA-256 accelerator and gives it base address `SHA256_BASE` = `0x400f8000`. Section 12.13 is that block. The published text of 12.13.1 says the caller writes the FIPS 180-4 padding; the block digests the blocks it is given. The published text of 12.13.2 says a 512-bit block takes 121 system-clock cycles with 32-bit DMA (57 of them in the core after the writes), which the datasheet states as 0.53 bytes per cycle and 79.3 MB/s at 150 MHz. One hash runs at a time. The Pico SDK entry point is `pico_sha256_try_start` / `update` / `finish`.

That block implements SHA-256 only. It is a backend for precompile id 2, installed through the row in section 1, with `sha2::Sha256` left in place when the row is absent. The output has to be the same 32 bytes the soft implementation returns, including the padding the caller supplies. Keccak, RIPEMD-160, blake2f, and the storage AEAD have no matching peripheral in the material opened here.

The RP2040 datasheet's processor configuration lists the single-cycle `MULS` and does not describe a SHA-256 peripheral. A search of that datasheet text found no SHA-256 accelerator. Raspberry Pi's own chip comparison lists cryptographic accelerators on the RP2350 and none on the RP2040. The image this repo builds is the `thumbv6m-none-eabi` image, and `link/rp2040.x` is the RP2040 map. An RP2350 backend is a different firmware target (Cortex-M33 is `thumbv8m.main`, and the chip can also run Hazard3). The peripheral address stays out of the RP2040 build.

## 4. Fully homomorphic encryption

Cost evidence, not a plan. The guest may later run a committed FHE bootstrap. This section is why that program is not linked into the image.

No library opened for this sketch fits a 264 KiB `no_std` Cortex-M0+ and still evaluates a homomorphic gate beside this interpreter.

TFHE-rs is the concrete Rust library. Its boolean API is `std` code: the bootstrap buffer in `boolean/engine/bootstrapping.rs` is a `Vec<u32>`. The crate docs for the JS/WASM build say some parameter sets produce keys that are too big for the 2 GB WASM heap. `BooleanParameters` says the "Big" public key can be extremely large and in some cases may not fit in memory, and that a non-cryptographer must stick to the provided sets.

The boolean sets published in the crate source, which the docs describe as 128-bit security with the stated error bounds, are:

| Set | LWE dimension | GLWE dimension | Polynomial size | Key choice | Stated error |
| --- | --- | --- | --- | --- | --- |
| `DEFAULT_PARAMETERS` | 805 | 3 | 512 | Small | about 2^-64 per bootstrap |
| `TFHE_LIB_PARAMETERS` | 630 | 1 | 1024 | Small | about 2^-165 per bootstrap |

The boolean API's coefficient type in that source is `u32`. An LWE body under the Small choice has `lwe_dimension + 1` coefficients, so the `DEFAULT_PARAMETERS` body is 806 × 4 = 3224 bytes before any serializer wrapper. That number is arithmetic from the published fields. A ciphertext was not serialized here, and the server key was not measured here. Zama's own TFHE-rs benchmark page times one boolean gate on an AWS `m6i.metal` with 512 GB of RAM: 8.8 ms for `DEFAULT_PARAMETERS` with concrete-fft, 6.8 ms with AVX-512, and 13.6 ms / 10.9 ms for `TFHE_LIB_PARAMETERS`. Those are host numbers. Zama's July 2024 note on the high-level (shortint) API, which is a different parameter family from the boolean sets, says the default expansion is about 8200 ciphertext bits per cleartext bit. A June 2025 write-up of one TFHE-rs application measured a 123 MB server key, compressible to about 27 MB. That figure is the author's measurement. The TFHE-rs manual does not print it.

The return path in this interpreter cannot carry that LWE body. `copy_input` uses a 2048-byte buffer, and `RET_BYTES` is 2048, split in half on a nested call. An EVM word is 32 bytes. A sealed storage record is 61 bytes. A few 3224-byte bodies fit in the 64 KiB heap or in leftover SRAM as a dedicated buffer. The evaluation key and the bootstrap `Vec` do not. The honest demo is a host process that links TFHE-rs, with one boolean gate (NAND or OR) under `DEFAULT_PARAMETERS` or `TFHE_LIB_PARAMETERS`.

Two arrangements are worth sketching, both as native sentinels:

- The firmware keeps a small number of LWE bodies in a buffer of its own, outside the EVM memory cap, and a new host callback in the style of `FetchFn` ships those bytes to the TFHE-rs process and copies the output body back. The sentinel's EVM-visible input and output stay inside the 2048-byte caps and can be handles plus a status.
- The firmware stores only a 32-byte handle in an EVM word or in the external store, and the host holds the bodies and the server key. This one needs no new SRAM budget.

In both arrangements the Pico never links TFHE-rs, and the server key stays on the host. The sentinel id is allowlisted and the bytecode is Merkle-checked, like any other native.

Concrete is Zama's host toolchain in front of TFHE-rs. OpenFHE is a C++ library. Its 2022 paper says secure CKKS bootstrapping has low arithmetic intensity and wants caches larger than 100 MB. The same TFHE-rs benchmark page times an OpenFHE boolean gate on that 512 GB machine at 172 ms (GINX, parameter set STD_128) and 78 ms with Intel HEXL. A 2025 desktop comparison of deep circuits measured on the order of hundreds of megabytes for depth-20 BGV and CKKS in both SEAL and OpenFHE (one reported point: SEAL BGV depth 20 at about 850 MB on Windows, OpenFHE under about 400 MB on Linux for the same depth). Those measurements describe deep circuits on PCs. The library vendors do not publish them as a minimum RAM figure. They are already three orders of magnitude past 264 KiB. No upstream `no_std` or `thumbv6m` port of OpenFHE, SEAL, or Concrete turned up.

Microsoft SEAL is the same class of desktop C++ library. The separate project SEAL-Embedded (TCHES 2021, Microsoft Research and the University of Michigan) is the embedded experiment that does exist. For CKKS with polynomial degree 4096 and at most three RNS primes of at most 30 bits, the paper says the library can be configured for 64–137 KiB of RAM and 1–264 KiB of flash data. The measured devices are an nRF52840 Cortex-M4 (256 KiB RAM, 64 MHz) and an Azure Sphere Cortex-A7. The thing it runs on the microcontroller is encoding and encryption. Homomorphic evaluation stays on a server running full SEAL, through an adapter. It is C and C++, it uses the Cortex-M4's wider multiply, and its RAM figure is for that encrypt path alone. Placed next to this image it would consume the entire 64 KiB heap at the low end of the range, on a core that does not have the M4 multiplier the paper's M4 numbers assume. It does not evaluate a gate, and it is not a TFHE boolean demo.

`h4n0/fhe-no-std` is a `no_std` fork of `fhe.rs` (BFV). The README calls it work in progress, says not to use it in production, and says it is unrelated to TFHE-rs. It documents no `thumbv6m` build and no RAM budget. That is the only `no_std` FHE crate the search turned up. It does not document a fit in what remains of this 264 KiB after the interpreter statics.

A later agent who wants a homomorphic demo should link TFHE-rs on a host and pass ciphertexts or handles across the native callback. Vendoring OpenFHE, SEAL, Concrete, or TFHE-rs into `crates/evm-fw` will not fit.

## 5. Equivalence when a precompile is swapped

A swapped implementation of precompiles 1 through 9 has to return the same bytes, and the same success-versus-revert distinction, as the Ethereum precompile. The local resource caps are this firmware's policy and travel with the wrapper.

Shared rules the current code already implements, which a plugin inherits by being called with the same `input` and `out`:

- Short inputs for ecrecover, ecAdd, and ecMul are padded with zeros on the right out to 128, 128, and 96 bytes.
- ecrecover with a bad `v`, an unparsable signature, or a failed recovery returns `PreResult::Ok(0)`. The call succeeds and the returndata is empty. Returning `Fail` there would revert the call, which is a different Ethereum outcome. High `s` is accepted. `k256` rejects a high `s`, and the current code maps `s` to `n - s` and flips the recovery id so the recovered address matches the precompile. EIP-2 low-`s` is the transaction-signature rule. A plugin that produces signatures for transactions follows low-`s`. A plugin that implements the precompile keeps accepting high `s`.
- SHA-256 returns 32 bytes. RIPEMD-160 returns 32 bytes with the 20-byte digest in the last 20 and zeros before it.
- identity copies the input. The current function returns `Fail` when the input is longer than `out`. That limit is the length of the call's return buffer. The yellow paper still defines identity as a copy of the input.
- modexp with a modulus length of 0 returns `Ok(0)`. A modulus of value 0 returns `mod_len` zero bytes. Operand lengths above 64 bytes return `Fail` because `MAX_MODEXP` is 64. Ethereum charges gas and can accept longer operands. The cap stays unless a later agent deliberately changes the firmware policy.
- ecAdd and ecMul return 64 bytes, or `Fail` on a point that is not on the curve. The point at infinity is 64 zero bytes. ecPairing requires a length that is a multiple of 192 and returns 32 bytes whose last byte is 0 or 1, or `Fail` on a bad point.
- blake2f requires 213 bytes and a final flag of 0 or 1, and returns 64 bytes. `MAX_BLAKE_ROUNDS` of 256 is a local cap. A round count Ethereum would still run can `Fail` here.

Address `0x0a` is EIP-4844 point evaluation. The EIP requires a 192-byte input (`versioned_hash`, `z`, `y`, 48-byte commitment, 48-byte proof) and, on success, a 64-byte return: `FIELD_ELEMENTS_PER_BLOB` (4096) and `BLS_MODULUS`, each as a 32-byte big-endian integer. A failed check fails the call. The current image returns `Fail` for every input, because it has no trusted setup. c-kzg-4844's constants are 4096 G1 points at 48 bytes and 65 G2 points at 96 bytes, which is 4096×48 + 65×96 = 202848 bytes of compressed points. The hex text file in that repository is larger still (the copy fetched here was about 788 KiB). 202848 bytes is larger than the 64 KiB heap and most of the 264 KiB SRAM, and the interpreter statics are already resident. A plugin that returns success without that ceremony breaks the precompile. A host that holds the ceremony can implement id 10 behind the same row, and then it has to match the 64-byte success value and the failure behavior in the EIP.

Storage AEAD is free of Ethereum equivalence. Ethereum account storage is not an encrypted precompile. The version byte, the nonce, the tag, and the additional data are this firmware's contract with the external store. Changing them is allowed, and it is a migration of stored records, which section 1 puts on the version byte.

A SHA-256 backend, soft or RP2350, is interchangeable only when the 32 output bytes match. A constant-time rewrite of the same ChaCha20-Poly1305 record is interchangeable at version `0x01`. A native sentinel has no Ethereum precompile to match; its ABI is whatever the Merkle-accepted bytecode documents.

## 6. Milestones

These are optional and unordered in priority. Each one leaves `precompiles::run` working when no row is installed.

1. Add the table and `install_crypto`, with the adapter into `register_native`. Ship no replacement rows. The existing host tests and the QEMU suite stay the check that the default path is unchanged.
2. Point `storage::seal` and `storage::open` at a function pointer whose default is the current `chacha20poly1305` 0.10 call. Build release, `default-features = false`. Read the Thumb for the seal path, including the widening multiply, before any change to the README's sentence about side channels. Keep `evm_u256_divmod` on the public opcodes.
3. If the device must sign, add a native sentinel that calls `k256` with a device scalar, `subtle` for the compares, and low-`s` on the signatures it emits. Leave the ecrecover precompile accepting high `s`.
4. On an RP2350 target only, install a precompile-2 row that drives `SHA256_BASE` and checks its digest against `sha2` on the same vectors. Leave the RP2040 image on `sha2`.
5. Stand up a host process that links TFHE-rs and evaluates one boolean gate under a published parameter set. Connect it with a host callback and a sentinel. Keep ciphertexts or handles as in section 4. Do not add TFHE-rs, OpenFHE, SEAL, or Concrete to the firmware crate.
6. Leave precompile `0x0a` returning `Fail` until a host holds the 202848-byte ceremony and returns the EIP-4844 64-byte success value.

## Sources checked

Opened 7 December 2026 unless the page itself carries another date.

- This tree: `README.md`, `crates/evm-rt/src/precompiles.rs`, `machine.rs`, `storage.rs`, `limits.rs`, `crates/evm-fw/src/main.rs`, `crates/evm-fw/asm/arith.S`, `crates/bn254/src/arith.rs`, the workspace and `evm-rt` Cargo manifests.
- `subtle`: <https://docs.rs/subtle/latest/subtle/>
- `ctutils`, including the note to prefer `subtle`, and RUSTSEC-2026-0385: <https://docs.rs/ctutils/latest/ctutils/>
- `k256` 0.13.4 and current README security notes: <https://docs.rs/crate/k256/0.13.4/source/README.md>, <https://docs.rs/k256/latest/k256/>
- Removal of fiat-crypto from `k256`: <https://github.com/RustCrypto/elliptic-curves/pull/59>, and the maintainer note on handwritten versus generated fields in <https://github.com/RustCrypto/crypto-bigint/issues/158>
- `p256` 0.14 README and `field32.rs`, and `p256` 0.13.2 `field.rs` / `field64.rs` on the `p256/v0.13.2` tag.
- `chacha20poly1305` 0.11.0 README: <https://docs.rs/crate/chacha20poly1305/latest/source/README.md>. NCC Group review (2020): the public report linked from that README.
- `sha2` 0.11.3 README (backends, no constant-time claim): <https://docs.rs/crate/sha2/latest/source/README.md>
- `sha3` README: <https://github.com/RustCrypto/hashes/blob/master/sha3/README.md>. `tc_keccak` timing section: <https://docs.rs/tc_keccak/latest/tc_keccak/>
- fiat-crypto README and the Rust modules `secp256k1_montgomery_32` and `p256_32` on docs.rs. Paper: "Arithmetic – With Proofs, Without Compromises", IEEE S&P 2019. Follow-up note on the lack of a formal constant-time proof: eprint 2021/549.
- RP2350 datasheet, RP-008373-DS (copy showing build date 1 October 2026): contents entry 12.13, introduction listing the SHA-256 accelerator, and `SHA256_BASE` `0x400f8000`. Section 12.13.1–12.13.2 body text as published at <https://docs.dirba.io/rp235x/12-13-sha-256-accelerator/>, including the 121-cycle and 79.3 MB/s figures. Pico SDK `pico/sha256.h`.
- RP2040 datasheet, section 2.4, fast multiplier, `MULS` timing of 1 cycle. Raspberry Pi microcontroller comparison (RP2040 security features listed as none; RP2350 listed with cryptographic accelerators).
- EIP-4844 point-evaluation precompile: <https://eips.ethereum.org/EIPS/eip-4844>. c-kzg-4844 constants `BYTES_PER_G1` 48, `BYTES_PER_G2` 96, 4096 G1 points, 65 G2 points, and `src/trusted_setup.txt`.
- TFHE-rs boolean parameters source (`DEFAULT_PARAMETERS`, `TFHE_LIB_PARAMETERS`), `BooleanParameters` memory warning, boolean bootstrap `Vec<u32>`, WASM 2 GB key note, and the boolean-gate benchmark table (m6i.metal, 512 GB): <https://docs.zama.org/tfhe-rs/> and docs.rs `tfhe` source. Zama, 5 July 2024, on the ~8200:1 high-level expansion. Third-party 123 MB server-key measurement: <https://jakelazaroff.com/words/homomorphically-encrypted-crdts/> (17 June 2025).
- OpenFHE paper, eprint 2022/915 (caches larger than 100 MB for the CKKS bootstrap discussion). Desktop depth-20 memory measurements: arXiv 2503.11216.
- SEAL-Embedded, TCHES 2021.3, Natarajan and Dai, and <https://github.com/microsoft/SEAL-Embedded>.
- `h4n0/fhe-no-std` README (WIP, not for production, not TFHE-rs).

## What this sketch did not verify

- No `cargo` build and no `thumbv6m-none-eabi` link of these crates was run. The expectation that the pinned versions link comes from this tree already depending on them for that target.
- No RustCrypto CI job named `thumbv6m` was found. "It is `no_std`" is not the same as "their CI builds this target."
- The `chacha20poly1305` constant-time paragraph was read from the 0.11.0 README. This tree pins 0.10. The 0.10 text was not opened as its own page.
- The compiler-rt helper that lowers a 64-bit multiply on `thumbv6m` was not read, so this sketch does not claim it is constant-time or variable-time.
- No TFHE-rs ciphertext or server key was serialized here. The 3224-byte LWE body is arithmetic from the published dimension and the `u32` coefficient type. The 123 MB figure is one external measurement of one application.
- The RP2350 throughput numbers (121 cycles, 79.3 MB/s) were read from a published rendering of datasheet section 12.13.2. The official PDF copy confirmed the section, the accelerator, and `SHA256_BASE`; the body of 12.13 did not come through as searchable text in that extraction.
- SEAL-Embedded's RAM range was not re-measured, and it was not built for `thumbv6m`. The static-RAM sum for this firmware is arithmetic over source constants. A linker map was not produced.
- `fhe-no-std` was not built. Its README does not claim an M0+ or a 264 KiB budget, and no other `no_std` FHE library with such a claim turned up.
