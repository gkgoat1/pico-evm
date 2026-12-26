# C2 — Chip protocol contracts (Trust M, ATECC608)

## Where this sits

Phase 3, with C1. The secure chip's **protocol is EVM**: the smart-card framing, the OIDs, the session, the error codes, the gate — all system contracts over one I2C transfer primitive (B4) and the tick primitive. Rust does not know what a Trust M is. This is the same split as the UI: Rust has the capability (move bytes to a chip on GP4/GP5), EVM has the logic.

## Read first

- `wedgie.dev/trustm.md` — the whole slot map (FACTORY_KEY E0F0, CERT E0E0, KEY2-4 E0F1-F0F3, RSA1/2 E0FC-F0FD, SESSION E100-E103, DATA F1D0-F1DB, BIG_DATA F1E0-F1E1, COUNTERS E120-E123, TRUST E0E8/E0E9/E0EF, UID E0C0, LCSG/LCSA), every call and its measured time on a V1, the security-event slowdown, the calls that lock the chip forever (`set_metadata`), the taken slots (KEY2/DATA[11] Safe Signer's, DATA[9] the post-quantum test's).
- wedgie `firmware/optiga.py` (API and OIDs), `firmware/trustm.py` (wire protocol: link reset, session open, `busy` guard, `hibernate`/`open`, error codes), `firmware/atecc.py` (wake, command framing + CRC, Random 0x1B, SHA 0x47, GenKey, Sign, Read/Write, lock state), `firmware/chipask.py` (the gate), `firmware/wedgie.py::chip()` (the host chip check answer), `rand`/`rand_below`/`rand_source` (RNG policy), `_find_rng` (the ATECC608-unlocked fixed-pattern check).
- `docs/plans/wedgie-firmware.md` §2.2 (chip contracts table), §3 invariant 6, §2.9 (I2C primitive), B4 (the primitive's API).
- D1 (the grants the gate checks against the registry), A2 (registry), the plan §2.2.1 (the manifest is the source of grants).

## What to build

1. **`chip` system contract** — the gateway apps call (grant-checked against the manifest's `chipuse`, read through the registry; an app without it reverts, as `chipask.py` does): `random(n)`, `genkey(slot) -> pub`, `sign(slot, digest) -> (r, s)`, `verify(digest, r, s, x, y) -> bool`, `verify_rsa`, `ecdh(slot, peer) -> secret`, `derive(...)`, `read(oid, offset, len)`, `write(oid, data)`, `counter(oid)`, `info()`. The **firmware's own** uses (the host chip check, RNG for the system, the XMSS-independent things) bypass the gate via a system caller.
2. **`chip.trustm` contract** — the Trust M protocol: the I2C frames (as `trustm.py` builds them), session open (link reset + open, the measured 46 ms), command/response lengths, the `busy` mutex (a system call cannot cut into an app's command — the wedgie has this for the USB chip check), `hibernate()`/`open(ctx)`, error codes as an enum, the 485-byte certificate read, the 140-byte DATA and 1500-byte BIG_DATA objects, the counters, metadata read (and a guarded `set_metadata` entry that A2's/UI's confirmation path uses — never a default).
3. **`chip.atecc` contract** — wake, command framing + CRC, Random (with the fixed-pattern detection: two reads equal → not locked → fall back to the RP2040 RNG, and `rand_source()` says so), SHA, GenKey, Sign, Read/Write, serial/lock state.
4. **RNG policy** in a system contract: `random(n)`, `rand_below(n)` (rejection sampling with the 32-byte pool), `rand_source()` — a Trust M's TRNG first, an unlocked ATECC608's fixed pattern detected, the RP2040's RNG last. The primitive is `rng_bytes` (B4).
5. **The host chip check** (`chip` request): Trust M signs `sha256("wedgie-chip-v1" + nonce + 100 random bytes)` with E0F0, returns cert + r + s + v=1; ATECC608 returns the SHA over 100 random bytes + two Random reads + serial + lock state. Match `wedgie.py::chip()`'s JSON fields (the host verifies it).
6. **Grants and slots**: the manifest's `chipuse` per app (a developer-mode app's `chipuse` is one of the grants the red developer screen lists and the person consents to); the slot conventions (KEY2/DATA[11] Safe Signer's, DATA[9] post-quantum, others KEY3/KEY4); the gate reads the registry's cached grants (the manifest is the source, A2).
7. **Latency** is a property of the contract calls: a Trust M sign is 140 ms, genkey 157 ms, RSA-2048 genkey 25 s. The `ui.progress` bar covers long calls; the chip contract's waits park the frame (D1's yield-on-native) so the USB task and power timer keep running.

## Checks

- Host tests with a mock I2C primitive (a scripted chip simulator): the Trust M session open, a sign call, an ATECC608 command with CRC, the gate's decision table (chipuse in the manifest true/false, developer-mode grant, system caller), RNG policy (chip present, unlocked ATECC, no chip).
- On hardware (B4+B1): a probe contract that runs the redoable calls from `trustm.md` (random, sign+verify, ECDH, one DATA object and one counter put back, hibernate + reopen) and prints pass/fail with timings. Never KEY2/DATA[11]/DATA[9]; never `set_metadata`.
- `xmss` (A1) is independent of the chip; the chip check keeps its own JSON shape for the host.

## Risks and notes

- **Locking is permanent.** The metadata `C0` lifecycle only goes up; `genkey` into a slot destroys the key there. The Rust primitive cannot lock anything (it only moves bytes); the EVM contract is where the guard lives and where a comment must say so.
- The chip's two I2C wires are unencrypted and reachable from the spare STEMMA port (unchanged wedgie gap). The firmware does not re-verify the chip's answers (a 2.4 s cost in the wedgie's P-256 path; with XMSS this is no longer a release-verification question, but the chip check's answer is the host's to verify).
- No curve library in Rust is needed for releases any more. `p256` may stay only for the host-side check of the chip's certificate chain, or be dropped.
- 1500-byte BIG_DATA: a static buffer in the primitive, not on the stack.
