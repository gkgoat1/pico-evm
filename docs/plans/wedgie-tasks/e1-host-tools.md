# E1 — Host tools: XMSS keys, builder, signer, CLI, simulator

## Where this sits

Phase 8, starting with A1. Everything the firmware needs from a computer: generate the two XMSS keys, build the system contracts and app bundles and their roots, sign the two release lists, drive the new USB protocol, and run the whole thing without hardware. The wedgie's own tools are the reference for the *shape*: `tools/{sign,fw,release}.mjs`, `public/wedgie.py`, `tools/emu.mjs`.

## Read first

- wedgie `tools/sign.mjs` (the signing flow, the pre-sign checks, the gate), `tools/release.mjs` (list text, `published`, `checkFirmware`, `shelf`), `tools/fw.mjs` (manifest shape), `docs/APPS.md` (add/update/remove), `public/wedgie.py` (CLI subcommands and printed output).
- `docs/plans/wedgie-firmware.md` §2.3 (XMSS, the two lists, the trees), §2.6 (new protocol), §2.8 (transpiler/skill are D2/D3, not here), §7 (decisions).
- A1 (the XMSS parameters, list formats, the two keys), A2 (`wedgie-usb 2`, `install`, `install-dev`, `saves`), B5 (framing), C1 (styles to render), D1 (`wstd`).
- RFC 8391 / ePrint 2022/778 as in A1's sources.

## What to build

1. **`wedgie-xmss` host tool** (with A1's library): keygen (`sk_seed`, `pub_seed`, `root`), the signer state file (next leaf index; refuse to reuse), sign a message, verify. Height 16 is minutes on a host; keygen is a one-time offline ceremony. Two keys: system, apps.
2. **Builder** (a Rust host crate, e.g. `crates/wedgie-build`, reusing `evm-build`): given a directory with the system contracts or an app manifest + sources + assets, compile the contracts (Solar behind the `solar` feature), compute the system code root or the app code root + app bundle root (A1's leaf types), write the root binaries + a JSON manifest. It also produces the AOT table's input (the system-contract hashes) for `evm-fw/build.rs` (D1).
3. **Signer.** Sign the `wedgie-release 2` (system) and `wedgie-apps 1` lists with the corresponding XMSS key. There is no Secure Enclave/YubiKey signing path any more (the key is an XMSS seed, not a P-256 key); the ceremony is offline: the seed lives on an offline medium, the state file is backed up, the signer refuses a reused leaf, and the tool prints the serial it signed. Keep the two-key separation (system vs apps) enforced in code.
4. **`wedgie.py` CLI** (a Python fork or a Rust binary with the same subcommands) speaking `wedgie-usb 2`: `list`, `hello`, `shot`, `press`, `install`, `install-dev` (developer mode: any grant, consented on the red screen — was `install-unsigned`), `uninstall`, `ls`, `saves`, `debug`, `update` (system list), `--port`/`--id`. Reuse the wedgie's subcommand names where they still mean the same thing; drop `run`, `unlock` (no REPL), and the MicroPython-only ones. The signature of a list travels as a separate length-prefixed frame (B5/A1).
5. **Simulator.** A host binary that runs the firmware's EVM logic against a headless canvas + fake primitives (fake keys, fake chip, fake store, fake clock), renders frames to PNG at 240x240 and 128x64, and exposes the `tools/emu.mjs`-like API (status, screen, history, press, hold, shot, wipe). Used by CI (golden images), by D2/D3's app ports, and by agents.
6. **Golden-image harness** for C1: render each style × screen, compare with checked-in PNGs, show the diff on failure. `docs/` gets a page of the current looks.
7. **Manifest validator** (`wedgie.json` v2: `mod` rules 2–20 `a-z 0-9 _`, must not shadow a firmware or system name; files `<mod>*`; icon 12×12; label; the manifest is the single source of grants: contract `{addr, hash}` list where `addr` is the CREATE2 content address of the bytes (zero deployer, zero salt, salt increments for duplicates), `assets`, `grants` (`chipuse`, `usb`, `net:<host>`, `net:chain`, `style.set`, capability mask), `dev` controls), shared by the builder, the CLI and D2/D3. The builder computes the address and refuses a manifest whose addr/hash disagree.

## Checks

- `cargo test` on the new crates: keygen/sign/verify round-trip, the state file refuses reuse, a tampered list fails, the two keys do not cross-verify; build a system set and an app bundle and verify both roots; the manifest validator's positive and negative cases.
- Simulator: the example `wstd` app's script (draw, ask, save, reload) produces the PNGs; the golden harness passes on a clean tree and fails on a one-pixel change.
- CLI: against QEMU (a socket shim) or hardware: `list`, `hello`, `install`, `install-dev`, `ls`, `saves`.

## Risks and notes

- No test key that a release profile would accept: the XMSS backend is hash-based, so a test key is just a test seed — keep the seed file out of the repo, and make the signer print loudly when it signs with a dev seed.
- The simulator measures nothing; frame timings come from hardware (E2's board probe).
- wedgie.dev/virtual runs MicroPython on rp2040js and cannot run this firmware; the simulator is this project's substitute.
