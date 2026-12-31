# M4 cost measurements

Date: 2026-12-31
Branch: `feat/lwe-m4`
Signer commit: `72c76d6`

## Results

| Measurement | Result | Meaning |
| --- | ---: | --- |
| Signer replay-counter delta | 224,954,647,177 | QEMU instructions from `.. m4-signer` to `m4 signer ok` |
| Signer wall time, separate plain run | 122 s | Host-dependent wall time for four attempts |
| Verifier wall time, plain run | 125 s | Host-dependent wall time for valid and tampered inputs |
| Clean M4 suite | 4 m 20.4 s | All M4 and existing firmware tests |
| Combined prototype+M4 suite | 4 m 29.4 s | Includes prototype sign/verify and all M4 tests |
| PIC image | 8,220 B | Fourteen relocatable entries plus header, table, and pool |
| CoreArena | 55,188 B | 52 KiB data plus code window, pool, and metadata |
| Signer artifact | 6,097 B | Outer preprocessing, nonce loop, and publish |
| Attempt artifact | 5,935 B | One rejection attempt per external call |
| Verifier artifact | 6,493 B | Signature verification and tamper rejection |

The signer succeeded on attempt four with 60 hints. Its replay-counter delta is
for the complete signing operation, including all four attempts and signature
readback. It is not a per-attempt measurement and not a hardware cycle count.

## Method

The signer counter uses QEMU record/replay with `shift=0`. The monitor's
`info replay` values were:

```text
start: 25,769,803,764
end:  250,724,450,941
delta: 224,954,647,177
```

A separate run without recording measured wall time using the step markers:

```text
signer:   122 s
verifier: 125 s
```

The verifier was run with valid and tampered inputs. Wall times depend on the
host and are not cycle measurements.

## Limitations

- QEMU instruction counts are emulated instructions, not RP2040 cycles.
- Verifier record/replay aborted inside QEMU with
  `Assertion failed: (diff >= 0), function replay_advance_current_icount,
  file replay-internal.c, line 285`. Therefore no verifier instruction delta is
  claimed. Its wall time comes from the successful plain run.
- Hardware cycle count and actual stack high-water mark remain unmeasured.
  The 19.9 M-cycle reference comparison is still open.
- Streaming matrix rows saves 16 KiB versus storing the full matrix, but repeats
  expansion work across rejection attempts.

## Reproduce

Build and run the M4 image:

```sh
cargo build --release -p evm-fw --target thumbv6m-none-eabi --features lwe-m4
qemu-system-arm -cpu cortex-m3 -machine mps2-an385 -nographic \
  -semihosting-config enable=on,target=native \
  -kernel target/thumbv6m-none-eabi/release/evm-fw
```

For the signer counter, add `-icount shift=0,align=off,sleep=off,rr=record,rrfile=FILE`
and query `info replay` through the monitor at the signer markers. Use a plain
run for wall time; verifier recording is unreliable in the current QEMU build.
