# M4 cost measurements

Date: 2026-12-31
Branch: `feat/lwe-m4`
Pre-opcode baseline: `72c76d6`

## Current device path: KECCAKF1600

The ML-DSA contracts now use `ShakeNative`, a packed 200-byte sponge state,
and opcode `0x21`. The original Solidity permutation remains as `Shake` for
chain targets without the opcode. Exact signature and tamper-rejection vectors
still pass.

| Measurement | Before `0x21` | Current | Meaning |
| --- | ---: | ---: | --- |
| Signer wall time | 122 s | **5 s** | Four attempts, plain QEMU run |
| Verifier wall time | 125 s | **5 s** | Valid and tampered inputs, plain QEMU run |
| Clean M4 suite | 4 m 20.4 s | **17.231 s** | All M4 and existing firmware tests |
| Combined prototype+M4 suite | 4 m 29.4 s | **18.908 s** | Prototype and M4 tests |
| Default suite | about 6 s | **6.497 s** | No LWE feature |
| Signer artifact | 6,097 B | **4,406 B** | Outer preprocessing, nonce loop, publish |
| Attempt artifact | 5,935 B | **4,152 B** | One rejection attempt per external call |
| Verifier artifact | 6,493 B | **4,812 B** | Verification and tamper rejection |
| PIC image | 8,220 B | **8,220 B** | Fourteen entries plus header, table, and pool |
| CoreArena | 55,188 B | **55,188 B** | Data, code window, pool, and metadata |

The signer still succeeds on attempt four with 60 hints and returns the exact
2,420-byte reference signature. Wall times are host-dependent and are not gas
or hardware-cycle measurements. This firmware has no gas meter, so the M3
chain-gas before/after target remains unmeasured.

## Baseline instruction counter

Before the opcode integration, the signer replay-counter delta was
**224,954,647,177 emulated instructions**, measured from `.. m4-signer` to
`m4 signer ok`:

```text
start: 25,769,803,764
end:  250,724,450,941
delta: 224,954,647,177
```

That count includes all four attempts and signature readback. It is not a
per-attempt or hardware-cycle count. No current instruction delta is claimed:
record/replay again aborted inside QEMU at the verifier with
`Assertion failed: (diff >= 0), function replay_advance_current_icount,
file replay-internal.c, line 285`. Current timings therefore come from
successful plain runs only.

## Remaining measurements

- RP2040 hardware cycle count and actual stack high-water mark.
- Chain-target gas before/after `0x21`; the device has no gas meter.
- The 19.9 M-cycle reference comparison remains open.
- Streaming matrix rows saves 16 KiB versus storing the full matrix, but
  repeats expansion work across rejection attempts.

## Reproduce

Compile the contracts and run the M4 image:

```sh
cargo run --release -p evm-build --features solar -- \
  --out /tmp/m4-solar \
  --item MldsaVerifier:13:contracts/MldsaVerifier.sol \
  --item MldsaSigner:14:contracts/MldsaVerifier.sol \
  --item MldsaChallenge:15:contracts/MldsaVerifier.sol
cargo build --release -p evm-fw --target thumbv6m-none-eabi --features lwe-m4
qemu-system-arm -cpu cortex-m3 -machine mps2-an385 -nographic \
  -semihosting-config enable=on,target=native \
  -kernel target/thumbv6m-none-eabi/release/evm-fw
```

Use plain runs for wall time. Verifier record/replay is unreliable in the
current QEMU build.
