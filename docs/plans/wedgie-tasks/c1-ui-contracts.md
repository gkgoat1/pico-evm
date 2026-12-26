# C1 — UI contracts: the look, in many styles, and this project's own

## Where this sits

Phase 3. The look moves **into EVM**: `ui` and `style.*` are system contracts (AOT-threaded, system root). Rust provides only the canvas primitives (B2) and the key scan (B3). This brief is the semantic UI, the style system, six styles (including `wedge`), the overlays and the golden images — all Solidity, checked, no `assembly`.

## Read first

- wedgie `firmware/ui.py` (all of it: the palette, `COLS_SMALL/COLS_BIG`, `wrap`, `right`, `band`, `title`, `say` with `{g}{r}{k}`, `page`, `buttons`, `check`, `warn`, `PULSE`, `mark`, `ask`, `wait`, `SETTLE = 600`, `ASK_MS = 60000`, `drawn`, `said_no`, `signed`, `progress`), `firmware/small.py` (128x64 layouts), `firmware/oled.py` (the 1-bit mapping rule), `docs/STYLE.md` (the rules; §0 few words big, §1 busy = the boot loader, §2 palette hex values, §3 three screens, §4 buttons and words — never a button letter on screen, `{g}` squares, Title Case, hint at bottom in MUTED, 8 px font 28/15 chars — §5).
- `docs/plans/wedgie-firmware.md` §2.2 (system contracts table: `ui`, `style.*`, `canvas`, `keys`), §2.4 (UI in EVM, primitives, more colours, overlays), §2.5 (`wedge`).
- B2's primitive list (`text(x, y, bytes, colour, scale)`, `fill_rect`, `palette_set`, `present`, `present_rect`, `art`), B3's key scan (mask word, physical flag).
- C2 (the chip gate uses `ui.ask`), A2 (install questions use `ui.ask` with the `sig` callback).

## What to build

1. **`canvas` system contract**: the app-facing draw gateway — `fill`, `fill_rect`, `rect`, `hline`, `vline`, `line`, `ellipse`, `poly`, `text`, `blit`, `scroll`, `art`, `tint`/`palette_set`, `present(y0,y1)`, `present_rect`, `backlight` — grant-checked (any app may draw), forwards to the primitives. 8-bit indexed colour: a colour is an RGB triple the caller passes; the contract caches the nearest palette index (a small mapping) and calls `palette_set` when it needs a new entry. 256 entries, set by EVM.
2. **`ui` system contract**: the semantic API as public entry points that any app may call:
   - `page(head, lines, hint)`
   - `ask(question, big, lines, yes, no, ms, scary, sig, hold) -> bool` — the question state machine: **physical keys only** (B3's flag), drop presses in the first 600 ms, `ms` timeout is a no, while the `sig` check runs a red press answers and a green is dropped and the mark (`PULSE` dot → check / warning) is drawn, `hold` reads the pin itself, `scary` is white on red with the warning header, `big` drawn huge. This is the one place the invariants 2, 3, 4 live; write it as a state machine with explicit transitions and test every cell.
   - `progress(title, step, bar)` / `progress_to(fraction)` / `progress_step(text)` — the segmented bar and the step line
   - `say(text, y, colour, scale)` with `{g}{r}{k}`, `title(text, y)`, `wrap(text, n)`, `right()`
   - `check(x,y)`, `warn(x,y)`, `mark(x,y,state)` (the pulse pattern)
   - `error(text)` — the wedgie-broke screen
   - **overlays**: the battery/phone corner, the red `unsigned` border, the ship-mode off screen; they draw after the style, and no style can skip them.
3. **`keys` system contract**: per-caller edge/hold state (the primitive gives a level mask + physical flag; the contract derives `pressed`/`held` per app and per system caller, the four-button ship chord timer for `power`). Question reads ask `ui` with the physical flag.
4. **`style.*` system contracts** (or one contract with a dispatch table — one per style keeps each AOT image small): each renders the same semantic calls in its own palette and geometry and declares `supports(width, height, colour_bits)`:
   - `classic` — the wedgie.dev look exactly: palette `WHITE #fefefe`, `INK #1a1b1a`, `MUTED #787b78`, `GREEN #22c452`, `GREEN_D #168c34`, `GREY #a9aaab`, `RED #e3312c`; waistband stripes; green yes bar, red no bar; 8×8 font; 28/15 chars; hint at the bottom. Byte-for-byte geometry where the wedgie's own screenshots can be compared.
   - `mono` — 1-bit, 128×64 OLED; the only style that supports 128x64 (replaces `small.py`)
   - `terminal` — green on black, prompt, scanline
   - `paper` — light ground, dotted rules, no stripes
   - `arcade` — chunky, bold, sticker-like
   - **`wedge`** — this project's own, §2.5: near-black `#0d0f0e` ground, `#22c452` accent, `#fefefe` ink, `#ffdc00` warning, `#787b78` muted; full-bleed header bar with the diagonal cut; filled green yes bar (right) / outline red no bar (left), the hold edge grows across the yes bar; 16-segment progress bar; 8×8 font scaled 1–3 with a one-pixel shadow; numerals at scale 3.
5. **Style rules as contracts/tests**: no button letter in a drawn string, Title Case names, one busy screen, no "…"/"loading…"/"working…", no second progress bar. A static check over the system-contract sources plus the golden images.
6. **Golden images** (with E1's simulator): each style × {page, ask, ask-with-check, ask-scary, progress, error} at 240x240 and, for `mono`, 128x64. `classic` compared against the wedgie's own screenshots (`public/img/look/*.png` in wedgie-dev, or a capture from the virtual wedgie).

## Checks

- Golden images checked in; the classic set matches; the style rules test passes.
- The question state machine's matrix (settle, timeout, hold, sig, scary, physical) passes as a host test over the contract (a Solidity test harness or a host EVM run of the contract).
- On hardware (B2+B3+B1): each style's page and ask on the real panel, one photo each; `mono` on the OLED or a simulator render.
- Timing: the question's draw + present and the check's verify wall time recorded.

## Risks and notes

- The UI is now AOT-threaded EVM: fast, but it must be small per contract (`MAX_CODE` 24,576; `CODE_WINDOW` 4096). If `ui` plus all styles do not fit one contract, the style split (one contract per style, selected by the registry) is the design.
- Keep the wedgie's `ask` semantics exactly: a computer's `press` can never answer (B3's physical flag is the mechanism), no press in the first 600 ms, timeout = no, one question at a time, a no holds for FULL CONTROL-style questions (now the unsigned-app screen, A2).
- The 256-colour framebuffer is B2's; the style contracts only name RGB triples and ask for palette entries.
- `ui.progress` in the wedgie drew straight to the panel and cost ~9 KB; here it draws into the framebuffer and presents; the "an app's next fill clears it" rule stays.
