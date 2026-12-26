# B2 — Display primitives (ST7789 240x240, SH1107 128x64, 8-bit colour)

## Where this sits

Phase 2. Rust provides only the canvas **primitives**; the look is EVM (C1). The panel is an ST7789 240x240 on SPI1, or an SH1107 128x64 on the same pins. This brief is the framebuffer, the palette and the panel drivers — no styles, no layout, no colours named by meaning.

## Read first

- wedgie `firmware/splash.py` — ST7789 init (`_SETUP`: `0x36 0x70` rotation, `0x3A 0x05` 16-bit, porch/gamma/inversion), reset timing, `window()` (0x2A/0x2B/0x2C), `SPI_HZ = 62_500_000`, `show(path, keep)`.
- wedgie `firmware/lcd.py` — pins (DC 8, CS 9, SCK 10, MOSI 11, RST 12, BL 13), `PALETTE`, `_LUT` (index → byte-swapped RGB565), `rows565`/`_pairs565`, `show(y0,y1)`/`show_rect`, the `960 // n` rows-per-piece rule, `art()`, `tint()`, `fill()`, the clock comment (125 MHz → 62.5 MHz SPI). The wedgie's 16-colour/4-bit buffer is **superseded**: this firmware uses 8-bit indexed (256 colours) per the plan §2.4/§2.7, or 4-bit if RAM forces it.
- wedgie `firmware/oled.py` — SH1107 setup bytes, 128x64, `_bits` (row → 16 bytes, right-to-left, low bit first, panel mounted turned around), A GP17 / Y GP15. (The `mono` style is C1's; this is just the panel.)
- `docs/plans/wedgie-firmware.md` §2.4 (more colours), §2.7 (RAM: 57,600 B for 8-bit, 28,800 B for 4-bit), §2.9 (driver table).
- Measured wedgie numbers to not regress (`code.md`): full `show()` ≈ 25 ms, `show(y0,y1)` 24 rows ≈ 2.4 ms, `show_rect(32x32)` ≈ 1.8 ms, `fill()` 4.2 ms (MicroPython; Rust should beat them — record).

## What to build

1. **Framebuffer primitive.** One static array: 240×240, 8-bit index (57,600 B) or 4-bit (28,800 B) — one `const` switch; a 256- (or 16-) entry palette of RGB565 words, settable by the `palette_set(index, r, g, b)` primitive (0..255, nearest-colour option by a `palette_nearest(r,g,b) -> u8` primitive the EVM calls). The EVM's `canvas` (C1) owns the palette policy; this primitive just stores and converts.
2. **Primitives** (each a `NativeFn`, system-caller only, no policy): `fill(colour)`, `fill_rect(x,y,w,h,colour)`, `rect(x,y,w,h,colour)`, `hline`, `vline`, `line`, `ellipse(x,y,rx,ry,colour,fill)`, `poly`, `text(x, y, bytes, colour, scale)` with an 8×8 font (the wedgie's `framebuf` glyphs so `classic` matches; a `include_bytes!` table), `blit(x,y,w,h,sprite_bytes,key_colour)`, `scroll`, `art(x,y,w,h,blob,offset)` (RGB565 big-endian rows read from the store as pushed; one row of RAM), `present(y0,y1)` (full-width rows is the fast path), `present_rect(x,y,w,h)`, `backlight(pct)`.
3. **ST7789 driver**: init from `splash.py` with the "panel is already up" flag so the boot logo does not get a reset; row conversion through the palette table (index → byte-swapped RGB565), 4 rows at a time into a 960-pixel scratch; partial present bounds and the `960 // n` rows-per-piece behaviour; backlight PWM on GP13 (1 kHz).
4. **SH1107 driver**: init bytes from `oled.py`; 1-bit output by threshold rule (the wedgie's `sum(rgb) < 600` is the `mono` style's business, not the driver's: the driver takes an index and a bool map set by EVM, defaulting to the wedgie's rule); 128x64 geometry; present sends the whole 1 KB.
5. **Hooks**: a frame-about-to-present hook (the overlay draws after the style — C1), a first-present hook (the loader confirms an app's first frame).
6. **Timings**: on hardware measure `present()`, `present(y0,y1)`, `present_rect`, `fill`, `blit`, `text`, and the palette conversion; record the table.

## Checks

- Host test with a mock SPI that records commands and pixel bytes: the init sequence, window coordinates for a partial rect, the palette conversion for a few indices, the mono threshold rule.
- Simulator (E1) screenshot of a test card (colour bars, all palette entries, text at scales 1–3, a blitted sprite); on hardware the same card on the real panel and the timings.
- The framebuffer is a `static`; the linker map checked; no allocation.

## Risks and notes

- The peripheral clock (125 MHz) is B1's; verify the SPI ceiling here.
- 8-bit colour is 57,600 B against the plan's ≈38 KB headroom; if it does not fit with the rest, the 4-bit switch is one constant and the `classic`/`mono` styles are unaffected. Decide with a measurement, not by default.
- `text` takes bytes: the EVM's strings are bytes; the primitive does not parse UTF-8 beyond the 8×8 font's ASCII set.
- No `viper` tricks; the equivalent is a tight Rust loop.
