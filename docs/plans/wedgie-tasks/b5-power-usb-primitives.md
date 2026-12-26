# B5 — Power and USB primitives (ADC, VBUS, sleep, USB transport, framing)

## Where this sits

Phase 2. Two primitive groups: the battery/idle/ship **capabilities** (ADC read, VBUS read, sleep), and the USB **transport** (CDC-ACM + mass-storage, line framing). The policy — the battery curve, the 20 s idle timer, the ship chord and flag, the USB request state machine — is EVM (C1's `power` contract, A2's `installer`, D1's host bridge). This brief is what Rust does.

## Read first

- wedgie `firmware/power.py` — VSYS on GP29 (3:1 divider: `mv = adc * 9900 / 65535`), the measured `CURVE` (the whole table sits 450 mV low on purpose), VBUS on GP24 (or `WL_GPIO2`), 20 s idle → screen off + `lightsleep`, the wake press is swallowed, the corner box, the four-button chord, phone mode.
- wedgie `firmware/shipmode.py` — the `/.ship` flag, off until USB, dormant wake only on VBUS (GP24; the `DORMANT_WAKE_INTE` registers), the boot path checks the flag before the screen lights.
- wedgie `firmware/boot.py` — the watchdog scratch flags (the drive appears ~1 s after power-up and drops/re-enumerates the port; a soft reset must not re-add it; Y held at power-up skips the drive).
- `wedgie.dev/usb.md` — the request/answer shapes and the 6 KB line cap; the WEDGIE drive's knock and `REQ-<n>.TXT`/`ANSWER.TXT`.
- `docs/plans/wedgie-firmware.md` §2.2 (`power` contract, installer/host bridge), §2.9, §3.
- B1 (the clock, the scratch flags, the USB peripheral), C1 (`power` contract), A2 (dispatch), E1 (the host).

## What to build

1. **Power primitives**: `adc_read(channel) -> u16` (GP29), `vbus() -> bool` (GP24 / `WL_GPIO2`), `sleep_ms(ms)` / `sleep_until(tick)` (lightsleep for the idle path; the wake source is any key or VBUS), `ship_mode()` (the dormant wake on VBUS only, off until USB), `backlight_off()` / the display's own backlight primitive, `watchdog_flag(bit) / set_watchdog_flag(bit, on)` (the RP2040 scratch registers; the bits and meanings shared with B1 and A2). No curve, no timer.
2. **The idle/wake rule** lives in the EVM `power` contract: it reads ticks and the key activity (B3's mask) and decides; when it decides to sleep it calls the sleep primitive. The wake press is swallowed by B3's primitive.
3. **USB device transport**: `usb-device` 0.3.3 (or `embassy-usb` 0.6.0 if it pairs better with `embassy-rp` 0.10.0 — pick one, say why in the commit) with a composite: CDC-ACM at 115200 + a read-only mass-storage interface. Vendor `0x2e8a`, product name "wedgie".
4. **Line framing**: `usb_read_line(&mut buf) -> len`, `usb_write_line(&bytes)` with a 6 KB cap (a longer line is dropped, as the wedgie does), and the framed binary field the XMSS signature needs (A1/A2: a length-prefixed frame beside the text, since the signature is ~2.5 KB binary). `usb_present() -> bool` for the host bridge.
5. **The mass-storage WEDGIE drive**: a minimal FAT12/16 view over the store's `drive` region — `README.txt`, `SKILL.md`, the hidden `KNOCKA/B.TXT`/`REQ-*.TXT`/`ANSWER.TXT`/`PHONE.TXT`, the underwear icon as the volume label. The knock (reads spaced 0.3–3 s: B, A, B) makes the drive writable until unplug and drops the port for 2 s; a `REQ-<n>.TXT` write is a normal JSON request; answers go to `ANSWER.TXT` (2048 B ring, `#<count>` first line). If this does not fit the phase, ship the serial path and a drive stub with `README.txt` only; say so.
6. **Port drop rule**: the drive appears ~1 s after a real power-up (the watchdog scratch flag distinguishes it from a soft reset).
7. **No Wi-Fi**: the Pico W's radio stays off.

## Checks

- Host test: the line reader's cap, the frame reader, the sealed-matrix transport facts (the dispatcher is A2's).
- On hardware: the battery curve at two voltages against a meter, idle sleep after 20 s, a key wake does not reach the app, ship mode survives a reset and ends on USB; `wedgie.py` (E1) connects, `hello` answers, a save reads/writes; the drive appears and the knock works.

## Risks and notes

- USB TX/RX buffers are the biggest static cost; the wedgie's `usbdev.py` keeps a 6 KB line buffer plus packet buffers. Budget 8–10 KB against the plan's §2.7 headroom and record the number.
- The request parsing (JSON object → fields) is the EVM's job (A2/D1); this brief hands it bytes. If the EVM cannot hold a line, the primitive copies into a buffer the contract reads in pieces — state the max line and the piece size.
- Ship mode is a shipping-regulation requirement (USPS Pub 52, the wedgie's `shipmode.py` comment): the flag is checked before the screen lights and survives RESET.
