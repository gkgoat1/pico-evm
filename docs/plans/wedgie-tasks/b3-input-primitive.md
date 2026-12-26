# B3 — Input primitive (keys and joystick)

## Where this sits

Phase 2. Rust reads the pins and reports levels; the key state machine (edges, holds, the physical flag's use, the ship chord) is EVM (C1's `keys` contract, C2/B5's users). This brief is the primitive only.

## Read first

- wedgie `firmware/lcd.py` — `KEYS` dict (A=GP15, B=GP17, X=GP19, Y=GP21, up=GP2, down=GP18, left=GP16, right=GP20, press=GP3; active low, pull-ups), `Keys(physical=...)`, `pressed()`/`held()` (the edge model the EVM contract will reproduce), `press(k, ms)` (the virtual press the USB host sends).
- wedgie `firmware/power.py` — the falling-edge activity IRQ (`_touch`) for the idle timer, the four-button ship chord (`SHIP_MS = 10000`), the wake press is swallowed.
- wedgie `firmware/ui.py` — `ui.ask` uses `physical=True`; `wait()` drops presses in the first 600 ms.
- `docs/plans/wedgie-firmware.md` §2.2 (`keys` contract), §2.9 (driver table), §3 invariant 3.
- B5 (USB `press` request calls the virtual-press path), B2 (a test screen).

## What to build

1. **`keys_scan() -> u32` primitive**: sample the nine pins (active low), return a bitmask (bit order fixed and documented: A, B, X, Y, up, down, left, right, press). One call, no edge state. Debounce is sampling period; the wedgie does none beyond the edge model — the `keys` contract samples once per frame/UI tick.
2. **`keys_physical() -> u32`** (or a second word alongside): the mask of keys whose current level came from a pin, so a virtual press (from the USB `press` request) can never be read as physical. The mechanism: the USB `press` sets a virtual-held bit with a duration; the primitive returns `(physical_mask, level_mask)` and the contract decides. Keep the primitive dumb: two words.
3. **`press(key_bit, ms)` primitive** (system-caller only): the virtual press for the USB host and the simulator — sets the virtual-held bit for `ms`, never touches the physical word.
4. **Activity/wake**: an interrupt on any falling edge sets a flag the `power` contract reads (B5); the wake press from lightsleep is swallowed by the primitive (a flag the next `keys_scan` clears without reporting).
5. **Ship chord**: expose the four-front-buttons mask so the EVM's `power` contract times the 10 s hold; do not time it here.
6. **Simulator hook**: a host implementation fed from a script (E1) for the QEMU/sim builds.

## Checks

- Host test with a mock pin level source: the scan mask, the physical word untouched by a virtual press, the wake-press swallow, a hold does not re-report under the EVM's edge model (test the contract side in C1).
- On hardware: a test screen (B2 primitives) shows the mask; the wedgie-dev "Buttons" port (D2) is the long-form test.
- No allocation; no `std`.

## Risks and notes

- Active-low with pull-ups: a disconnected pin reads high; the board probe (E2) shows raw levels for a stuck cap.
- The joystick closes two switches on a diagonal; the mask reports both.
- The key pins are fixed by the screen hat; do not reassign.
