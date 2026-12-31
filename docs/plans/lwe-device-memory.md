# ML-DSA-44 device memory-layout experiment

Status: implemented behind the `lwe-device` firmware feature and passing on
QEMU MPS2-AN385 (cortex-m3) on 2026-12-31.

## Architecture boundary

This is a **memory-layout and differential-test prototype**, not the accepted
M4 deliverable. The accepted architecture in `lwe-jit-signing.md` keeps the
FIPS signer/verifier logic in EVM code and exposes NTT/POINTWISE/MATVEC/ROUND
through a position-independent LWE core. The feature-gated native id 3 here
runs the whole ML-DSA-44 sign/verify reference so that the workspace design can
be measured against known vectors. It must not be treated as the final scheme
boundary or enabled in production as a substitute for that architecture.

Run the experiment with:

```sh
cargo build --release -p evm-fw --target thumbv6m-none-eabi --features lwe-device
qemu-system-arm -cpu cortex-m3 -machine mps2-an385 -nographic \
  -semihosting-config enable=on,target=native \
  -kernel target/thumbv6m-none-eabi/release/evm-fw
```

The default firmware build does not contain this module or its test vectors.

## Measured firmware constraint

Before adding the experiment, the release image had:

```text
__sheap    = 0x20038610
_stack_start = 0x20042000
available  = 0x39f0 = 14,832 bytes
```

The linker places the heap and other large statics below the stack. Consequently,
adding a static arena consumes the same remaining region as stack usage. The
feature adds only a four-byte arena pointer to `.bss`; the arena and workspaces
live in the existing 64 KiB heap.

## Layouts compared

| Layout | Signing storage | Verification storage | Result |
| --- | ---: | ---: | --- |
| Full matrix plus array-expression reference | 73 KiB or more, plus large by-value returns | similar | Does not fit the 64 KiB heap; large returns also overflow the small stack region. |
| Streamed matrix, heap workspace (implemented) | **35,104 B** | **18,624 B** | Fits with headroom; host vectors and QEMU sign/verify pass. |
| Streamed matrix plus a full 16 KiB matrix cache | 51,488 B | 35,008 B | Technically close to the heap limit once the arena and request buffer are included; rejected for insufficient headroom. |
| Static staged arena instead of heap | Adds 6,564 B to `.bss` | same | Would reduce the already-small stack region to roughly 8.3 KiB; rejected. |

The implemented signing workspace holds NTT(s1), NTT(s2), NTT(t0), y, z, w1,
w0, h, the challenge polynomial, and one matrix-row scratch polynomial. It does
not hold the 4x4 matrix. Matrix rows are regenerated from `rho` with nonce
`(row << 8) + column`. During each rejection attempt, `z` changes from NTT(y)
to the final z, and `h` is reused for hint bits after its last arithmetic use.

The verification workspace holds NTT(t1*2^d), NTT(z), w1, decoded hints, the
challenge polynomial, and one shared scratch polynomial. UseHint updates w1 in
place. The same scratch polynomial serves matrix expansion and the per-row
challenge/t1 product.

### Heap high-water estimate for the sentinel test

```text
persistent staged arena       6,564 B
request buffer                1,152 B
sign workspace               35,104 B
                             -------
maximum live heap estimate   42,820 B
64 KiB heap minus estimate   22,716 B (before allocator metadata)
```

The request buffer is live while the native call allocates its workspace, so it
is included above. The machine's separate 2,048-byte native input buffer is
stack storage, not heap storage. Transient allocations are wiped before being
freed so secret signing intermediates do not remain in allocator memory. After
each transient workspace is freed, the device reports 6,564 B heap used (the
persistent arena).

## Stack-safe interface

`crates/lwe-core/src/mldsa44/device.rs` writes all large results into
caller-provided workspaces and output slices. Sampling and unpacking have
`*_into` forms. The original host convenience functions box a workspace and
delegate to this same implementation; tests also retain the original
array-expression functions as differential oracles.

Representative Thumb release frames, measured with `arm-none-eabi-objdump`:

| Function | Stack reservation including saved registers |
| --- | ---: |
| `sign_pre_into` | about 968 B |
| `verify_pre_into` | about 144 B |
| `poly_uniform_gamma1_into` | about 824 B |
| `poly_uniform_into` | about 424 B |
| `sample_in_ball_into` | about 400 B |
| `matrix_stream_into` | about 80 B |
| firmware `native_lwe` | about 80 B |

These are individual frames, not a measured stack high-water mark. The real
sentinel test additionally exercises the machine's 2,048-byte native input
buffer and dispatcher call chain.

## Native prototype ABI and checks

Requests have four big-endian ABI words (`op, slot, offset, len`), followed by
an optional payload. Chunks are at most 1,024 B. LOAD stages pk, sk, signature,
or pre-hash wrapper; SIGN and VERIFY operate on staged values; READ returns pk,
signature, or wrapper chunks. **The secret-key slot is write-only and READ(SK)
reverts.**

The QEMU feature test covers:

- direct sign/verify entry points against the reference pk/sk/signature;
- the actual sentinel fetch and native dispatch path;
- chunked loading of the 1,312 B pk, 2,560 B sk, and wrapper;
- deterministic signing and three-chunk readback of the 2,420 B signature;
- successful verification and rejection after changing the wrapper;
- rejection of secret-key readback.

The complete feature-enabled firmware suite passes in about 6.9 seconds on the
host running QEMU. The default suite also passes and contains no LWE test steps.

## Current M4 status

The separate `feat/lwe-m4` branch now implements the generic CoreArena,
thumb1 PIC entries, native transport, and checked Solidity signer/verifier.
The deterministic signer produces the exact reference signature and the
verifier accepts it and rejects tampering. The device contracts now use
`ShakeNative` over `KECCAKF1600`; the original Solidity permutation remains as
the chain fallback. See `docs/plans/lwe-m4-implementation.md` for the passing
relocation, paging, differential, and native-transport tests, and
`docs/plans/lwe-m4-cost.md` for before/after timings and artifact sizes. The
prototype remains available for cross-checks and disassembly.

Remaining work:

- Add sealed backing storage and data-page eviction if the resident data arena
  must grow beyond its current 52 KiB (55,188 B including code, pool, and
  metadata).
- Measure cycle count and actual stack high-water mark on hardware as well as
  QEMU. Streaming trades matrix expansion work for a 16 KiB memory saving,
  especially across rejection attempts.
- Complete the Lean correctness and cryptographic-security tracks.
