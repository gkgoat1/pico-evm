# D3 — Port skill (agentskills.io) and the tricky ports

## Where this sits

Phase 7. The baseline transpiler (D2) covers the simple apps. The tricky ones — viper pixel loops, sprites/art blobs, pacing, chip sessions, USB/net, clear-signing — are a **skill** in the [agentskills.io](https://agentskills.io) format so an agent can do them repeatably, and this brief is the skill plus those ports.

## The skill (agentskills.io format)

A folder `skills/wedgie-port/` (name `wedgie-port`) with:

- `SKILL.md` — YAML frontmatter `name` (1-64 chars, `a-z0-9-`, matches the folder), `description` (≤ 1024 chars, says what it does and when: "port a MicroPython wedgie app to Solidity for the wedgie EVM firmware — viper pixel loops, sprites, chip sessions, usb, clear signing"), optional `license: MIT`; body under ~500 lines with the procedure.
- `scripts/` — runnable checks: build the app (`evm-build`), validate the manifest, run the simulator script, run the style test, diff a golden image.
- `references/` — the details an agent loads when needed: the `wstd` API map, the chip gateway, the save layout, the frame-pacing rule, the viper→table/native decision, the acceptance bar, the known gotchas (the wedgie's measured costs, the 8192-byte resident memory, the 24,576-byte code cap).
- `assets/` — a manifest template, a `sim` script template, an icon template.

`SKILL.md` procedure (the loop):

1. Read `wedgie.json` and the app's Python; run the transpiler (D2) with `--partial`; read its report.
2. Classify each reported item: mechanical (transpile by hand), table (precompute a bytearray into a blob), native-backed (needs a primitive that does not exist yet — stop and ask), or drop.
3. For a viper per-pixel loop: decide table vs per-pixel `canvas` calls vs (last) a new primitive; the measured numbers (`code.md`: plain Python pixel 6.8 µs, viper 0.26 µs; a full-screen push ~25 ms on the wedgie) are the budget.
4. Pacing: the app's `entry` loop returns per frame to the host; `wstd.clock` provides `ticks_ms`; no `time.sleep_ms` inside the EVM.
5. Chip: declare `chipuse` in the app's manifest, use the `chip` gateway, pick the slots no one else uses, never lock.
6. Acceptance: the bar (builds, manifest, simulator through every screen, save survives, style test, frame time recorded, README).
7. Commit `[AI]` with the report.

Validate the skill with `skills-ref validate ./skills/wedgie-port` (the agentskills.io reference library) and keep the file references one level deep.

## The tricky ports

| mod | Why it is not baseline | What the port does |
| --- | --- | --- |
| `grove` | Big world, many sprites, a per-pixel-ish map | Sprite blobs + `canvas.blit`; measure frame time; a precomputed table if needed |
| `bunker` | Raycaster in viper (`bunker_draw.py`), 4 files incl. `bunker_art.mpy` | DDA columns in EVM or a precomputed ray table; `art` blobs; the fastest drawing path |
| `ethprice` | `net` (TLS), `chain`, `price` | **Deferred decision** (plan §7 #10): a TLS system contract via the Trust M or a screen that says it is not supported; do not fake it |
| `clearsign` | Data files, trusted roots, ERC-7730 rendering | Data under the bundle tree; the descriptor/token roots as data; the rendering through `ui`/`canvas` |
| `secret` | `usb: true`, ECDH, `net` | Needs a host protocol of its own; defer behind E1 and the net decision |
| `safe` (Safe Signer) | 15 files, `.mpy` blobs, `usb: true`, chip KEY2/DATA[11], clear signing | The largest port; do it when C1/C2/A2/D1 are stable; its clear-signing engine is the bulk |
| `pqsafe`, `slhdsasafe` | Post-quantum signature math in MicroPython | Big-number math in EVM (the `bn254` crate is alt-bn128 field arithmetic for the precompiles, not this); defer until the chip and the arithmetic budget are known |

Order: `grove` → `bunker` → `clearsign` → `safe` → the rest behind their decisions.

## Checks

- The skill validates with `skills-ref`.
- Each tricky port meets the acceptance bar (as D2's baseline ports do) and has a recorded frame time and a `sim` script.
- The skill's scripts run on a clean checkout.

## Risks and notes

- The skill must not promise a primitive that does not exist: step 2's "native-backed — stop and ask" is the honest path; a list of the primitives that exist is in the `references/` file (B2/B3/B4/B5).
- `safe` is the app that matters most and the one with the most host coupling; its `usb: true` mode is the one place the USB port changes hands.
- Keep every skill file under the sizes the agentskills.io spec recommends (SKILL.md < 500 lines; references loaded on demand).
