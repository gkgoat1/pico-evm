# B4 — Chip-adjacent primitives (I2C transfer, RNG, tick)

## Where this sits

Phase 2. The secure chip's **protocol is EVM** (C2). Rust does not know what a Trust M is. This brief is the three bare capabilities a chip system contract needs: move bytes on I2C0, get raw random bytes, read a millisecond tick. Plus the general `sha256` and `ticks_ms` primitives that other system contracts use.

## Read first

- `docs/plans/wedgie-firmware.md` §2.2 (chip contracts are EVM), §2.9 (driver table), §3 invariant 6.
- wedgie `firmware/trustm.py` (`trustm.bus(4, 5)`, the I2C framing and 400 kHz), `firmware/atecc.py` (the same bus, wake), `firmware/wedgie.py::_find_rng` (the bus pull-up check: read the pins before talking).
- `docs/sketches/hardware-coroutines.md` (I2C0 is GP4/GP5; the native that waits on an I2C transfer is the yield case).
- C2 (what the protocol contracts will call), D1 (the yield-on-wait shape for a native).

## What to build

1. **`i2c_write(addr, bytes) -> status` and `i2c_read(addr, bytes) -> status`** (or a combined `i2c_transfer`); the bus is I2C0 on GP4/GP5 at 400 kHz, 7-bit addresses (`0x30` Trust M, `0x60` ATECC608). No protocol knowledge, no retries policy beyond a timeout. The bus has pull-ups only if a chip board is attached: expose the pin levels so the EVM can say "no chip" the way `_find_rng` does.
2. **`rng_bytes(n) -> bytes`**: the RP2040's generator (`getrandbits`-equivalent). The policy (Trust M TRNG first, unlocked ATECC608 detection, RP2040 fallback) is the EVM's `chip`/RNG contract (C2).
3. **`ticks_ms() -> u32`**: a monotonic millisecond counter (embassy-time). Used by the UI's settle/timeout/hold, the chip protocol's busy/timeout, and the frame pacing.
4. **`sha256(data) -> 32 bytes`** if the precompile `0x02` is not the path chosen (A1 calls precompile `0x02` per hash first; a batch primitive is an optimisation if the XMSS verify measurement justifies it).
5. **Yield**: an I2C transfer that waits (the chip's busy time, a 25 s RSA genkey behind `ui.progress`) parks the frame via D1's native-yield record; a synchronous fast path is acceptable if it is bounded and documented (the wedgie measures a Trust M sign at 140 ms — long enough to park).
6. **Teardown/`hibernate`** is a protocol call (C2), not a primitive.

## Checks

- Host test with a mock I2C transport: framing bytes for a write+read, the pin-level read, the timeout path.
- On hardware (B1): a probe that scans the bus (`0x30`/`0x60`), reads a couple of bytes from the chip, checks `ticks_ms` advances, gets random bytes.
- No allocation; no `std`.

## Risks and notes

- **Do not put protocol logic here.** The Trust M's session, the ATECC608's CRC framing, the error codes and the slot map all live in C2's contracts; a primitive that "knows" an OID is the boundary violation this plan is avoiding.
- The I2C pins also reach the spare STEMMA port: an unplugged or foreign board may answer; the EVM's protocol contract (C2) is where the error handling lives.
- The chip's security-event counter slows the chip after ~1 event per 5 s; that is a protocol/scheduling matter (C2), not a primitive's.
