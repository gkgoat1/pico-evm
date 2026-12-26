# D2 — Baseline transpiler and the baseline ports

## Where this sits

Phase 6. The shelf is ported (no MicroPython on the wedgie, no firmware built-ins for apps). Most apps are plain Python over `lcd`/`ui`/`save`/`optiga`; a **baseline transpiler** turns those into Solidity against `wstd` (D1) automatically. This brief is the transpiler plus the seven baseline ports. The tricky apps (viper pixel loops, art blobs, chip sessions, usb/net, clear signing) are D3's skill, not the transpiler.

## Read first

- wedgie `code.md` (the app shape: `wedgie.json` `mod/name/about/files/entry/fw/label/icon/chip/usb/net`; the `ui` kit; `save`; `wedgie.rand`; `lcd` API; the measured numbers), `docs/APPS.md`.
- The baseline apps in `wedgie-dev/community/clawdbotatg/wedgie-<mod>/`: `welcome`, `buttons`, `keypad`, `g2048`, `blocks`, `blackjack`, `frog` (one file each except `blackjack`/`frog` deps; read every line — they are small).
- D1's `wstd` API and gateway; C1's `ui`/`canvas`/`keys` entry points; A2's `saves`; C2's `chip`.
- `crates/evm-build` (Solar, the pin library, runtime bytecode) and `docs/plans/wedgie-firmware.md` §2.8.

## The transpiler

1. **Input**: an app folder with `wedgie.json` and `<mod>*.py`. **Output**: `<mod>.sol` + helper `<mod>_*.sol` against `wstd`, a `wedgie.json` (v2: the manifest — contract `{addr, hash}` list, assets, grants), and a **report** of everything it could not translate.
2. **Python subset**: functions (no closures), `int`/`bool`/`str` (string literals as `bytes`, no f-string interpolation beyond `%` on numbers — report the rest), lists → fixed arrays where statically sized or small mappings, dicts → mappings, tuples, `for`/`while`/`if`/`elif`, `global` state → storage variables, constants, module-level `import`, `random` → `wstd.rand` (the chip's RNG via C2), `time.ticks_ms`/`ticks_diff`/`sleep_ms` → `wstd.clock`.
3. **API mapping**: `lcd.LCD()` → `canvas` handle + `present`; `lcd.fill/fill_rect/rect/hline/vline/line/ellipse/poly/text/blit/scroll/show(y0,y1)/show_rect/art/tint/backlight` → `canvas.*`; `ui.page/ask/progress/say/title/wrap/right/check/warn` → `ui.*`; `keys.pressed()/held()` → `keys.*` (bitmask); `save.store/load/delete/names` → `wstd.save.*`; `optiga.Chip()` + calls → `chip` gateway; `wedgie.uid/board/VERSION/rand/rand_below/rand_source` → `wstd`.
4. **Report** (the part that matters): every construct it could not translate, with file/line, so an agent (D3's skill) picks them up. The report is structured (JSON lines) and the transpiler exits non-zero if any app is not fully translated unless `--partial` is passed.
5. **Sprite/art handling**: a `.bin` art file becomes a blob in the app bundle (A1's inner tree) addressed by name; `lcd.art(...)` maps to `canvas.art(x,y,w,h,name,offset)`. A sprite sheet made at import (`framebuf`) is reported, not guessed — D3's skill handles it.

## Baseline ports (the seven)

| mod | What the port has to get right |
| --- | --- |
| `welcome` | The first-run walkthrough; chip/button checks; the smoke test for every gateway |
| `buttons` | Every key and diagonal; the timing game |
| `keypad` | The PIN pad and keyboard; `pin()`/`text()` become `wstd` helpers (other apps import them) |
| `g2048` | Saves round-trip; the "start at level 8" save edit (E1 simulator) |
| `blocks` | A real frame rate: the loop returns to the host per frame; measure |
| `blackjack` | First `chipuse` app: shuffle via `chip.random` |
| `frog` | Long-lived save state |

Each port: builds with `evm-build`, manifest validates (E1), runs on the simulator through every screen, a save survives a restart, the README says controls (`{g}` squares, not letters), saves, and chip slots, the style test passes (C1), frame time recorded.

## Checks

- Transpiler unit tests: the subset constructs; the API mapping table; a negative report for a viper block.
- The seven baseline apps transpile (or port with documented manual edits), build, run on the simulator; each has a `sim` script driving presses and asserting frames/saves.
- A report in `docs/` listing each app, transpiler coverage %, manual edits, frame time.

## Risks and notes

- The transpiler is a **baseline**: it must be loud about what it cannot do, never silently wrong. A wrong translation that compiles is the failure mode to guard against (the report plus a smoke run per app).
- MicroPython semantics that differ from Solidity: unbounded ints (EVM `uint256` is bounded but huge), negative numbers, division rounding, `str` formatting, `gc`. Report what is lossy.
- Do not pull MicroPython into the firmware as an "easier port": the direction is EVM/Rust only. The transpiler is a host tool and the source stays Python.
