# Plan: a wedgie core in Rust — EVM system contracts, hash-based signing, two roots

Status: proposal for review. **Base: `main` at `a387708`** ("Thread the interpreter, spill memory, and generate the harnesses."). This plan is a branch off `main`, not off `feat/lean-proofs`: nothing here depends on the Lean proof stack, the completed `evm-ref`/`mpc-ref`, or the proofs. Where a file has also moved on `feat/lean-proofs`, the state that counts is `main`'s. Phase 0 takes that branch's Rust pin (1.100.1) because it is the right bump for the crates here too.

Where this plan disagrees with `docs/plans/state-machine-and-mpc.md`, that plan still wins for the EVM and MPC engine. This plan is about the firmware around it.

Subplans live in [`docs/plans/wedgie-tasks/`](wedgie-tasks/README.md) and are written to be handed to one agent each.

---

## 0. What this is

A wedgie is a pocket computer and hardware signer: a Raspberry Pi Pico (RP2040, or RP2350 on a Pico 2), a Waveshare Pico-LCD-1.3 screen hat (240x240 ST7789, joystick, A/B/X/Y), and a secure chip (Infineon OPTIGA Trust M at I2C `0x30`, or ATECC608 at `0x60`) wedged between them on I2C. It ships with a **MicroPython core**; this plan replaces it with this repository's Rust/Thumb EVM firmware.

Four load-bearing choices distinguish this from a straight port:

1. **Everything above the hardware is EVM.** The UI layer, the style system, the chip protocol, the install protocol, the privilege check and every app are contracts. Rust provides **capabilities** — thin `NativeFn`s that move bytes to and from hardware (draw a rect, read keys, read/write I2C, read/write flash, hash, tick) — and no policy.
2. **Signing is hash-based: XMSS over WOTS+C.** No elliptic-curve release keys. Two independent schemes: a **system root** and an **app root**, each a WOTS+C one-time signature in an XMSS Merkle tree, with its own key and its own Merkle root.
3. **Two code roots, two privilege levels.** System contracts are verified against the system root, are AOT-threaded, and are the only contracts that can call a native. App contracts are verified against the app root, run in the byte interpreter, and reach capabilities only through system contract entry points that check `msg.sender` and the grants the device reads from the app's **own signed manifest**. The sandbox is the separator; a developer-mode app can be given any grant (or lower-level control) after a consent question, and release apps remain confined. Signing can be dropped in the future without losing the sandbox; until then the manifest signature is what makes a release app's grants trustworthy.
4. **No MicroPython, no fixtures.** Apps are ported (a baseline transpiler plus an agent skill for the hard parts). The ten solc fixtures, `ROOT.bin`, the spec driver and the fixture suites are dropped. AOT is for system contracts only.

The wedgie's product invariants are not renegotiated (section 3).

---

## 1. What exists today, on each side

### 1.1 The wedgie core (MicroPython, firmware 0.3.92 at the time of writing)

Fetched and read for this plan from `github.com/clawdbotatg/wedgie-dev` (`firmware/`, `tools/`, `docs/`, the guides at `wedgie.dev`).

| Piece | Facts |
| --- | --- |
| Boot | `boot.py` turns Ctrl-C off first thing, checks ship mode (`/.ship`), hard-resets if a computer was left open, draws the logo (`splash.py`, ST7789 init, SPI 62.5 MHz), then adds the WEDGIE drive (`wedgiedrive.py`). `main.py` seals, resumes a pending job, runs `loader.load()`, then `slot.run()` forever. |
| Slot | `slot.py`: one app (`apps.json`), imported by module name; an app has an optional `entry`; a soft `machine.Timer` serves USB every 60 ms; `_Timer` wrapper drops ticks that would starve USB. |
| Screen | `lcd.py`: 240x240, 4-bit palette framebuffer (29 KB), 16 colours, RGB565 conversion on the way out, `show(y0,y1)` / `show_rect`, `art()` RGB565 from flash, `tint()` nearest-colour override, partial pushes. `oled.py` / `small.py`: SH1107 128x64, two keys. |
| Input | `lcd.KEYS`: A=GP15 (green/yes), B=GP17, X=GP19, Y=GP21 (red/no), up=GP2, down=GP18, left=GP16, right=GP20, press=GP3; active low, pull-ups. `Keys(physical=True)` ignores USB presses; `ui.ask` always uses it. |
| Lock | `wedgie.SEALED`, `kbd_intr(-1)`; only a real green press answers; questions ignore presses for 600 ms; 60 s timeout is a no; one question at a time; a no to FULL CONTROL holds until unplugged; FULL CONTROL needs a 3 s hold; the `modified` flag leaves a red border on every screen. |
| Signing | `tools/sign.mjs`: `release/firmware.txt` (`wedgie-release 1` / `version` / `<sha256>  <name>` lines / `@apps  <sha256>` / `@serial  N`) signed with one of two **P-256** keys (Mac Secure Enclave, YubiKey). On the device `wedgie.release_ok`: Trust M verify (0.2 s) else pure-Python `p256` (2.4 s). Checked **while the question is up** (green check / red warning); yes is grey until it ends. `@serial` only goes up — rollback is refused. |
| Installs | `job.py`: one signed list per job, `sums`, `put` chunks, `commit`; every file must match the list; write list cannot omit required files; saves and core files (`KEEP`) are protected; a job does one thing. `@app  {json}` lines (mod, name, entry, usb, chipuse, files) and `@apps` hash the app list. |
| Apps | A folder: `wedgie.json` (mod, name, about, files, entry, fw, label, icon, chip, usb, net) + files named `<mod>*`. Shelf repos pinned to a reviewed commit (`community.json`), version `v` = hash of file hashes. 16 carts; core is 31 files, ~390 KB; everything published is ~825 KB. |
| Saves | `/saves/<mod>/`, atomic temp+rename, survives installs, flash-full raises under 32 KB free, any plugged-in computer can read them with no press. |
| Secure chip | `optiga.py` / `trustm.py`, `atecc.py`. Trust M: random, genkey, sign, verify, ECDH, derive, RSA, DATA/BIG_DATA, counters, metadata, hibernate. `chipask.py`: only apps whose signed `chipuse` is set may open the chip; otherwise the person is asked. KEY2/DATA[11] are Safe Signer's; other apps use KEY3/KEY4. |
| Power | `power.py`: VSYS on GP29 (3:1 divider), the measured curve, VBUS on GP24 (or `WL_GPIO2`), 20 s idle → screen off + lightsleep, wake press is swallowed, ship mode (four buttons 10 s, off until USB, persists across RESET). |
| USB | CDC-ACM, 115200, JSON lines: `hello`, `ping`, `chip`, `ls`, `get`, `rm`, `shot`, `press`, `stop`, `reboot`, `open`, `job`, `sums`, `phone`, `remount`, `net`, `tcp`. Mass-storage WEDGIE drive (read-only until a knock). |
| Net | `net.py` + `tls.py`: the wedgie runs TLS 1.3 itself (the Trust M does ECDH and ECDSA) through the host as a byte carrier. |
| Clear signing | Safe Signer trusts descriptor/token data under two Merkle roots (`safe_roots.py`) — an existing in-house use of Merkle roots for data. |

### 1.2 This repository, on `main`

| Piece | Facts |
| --- | --- |
| Interpreter | `crates/evm-fw/asm/evm.S` + `arith.S`, Thumb-1, `-mcpu=cortex-m0plus -mthumb`, one entry `evm_exec`, host calls through `EvmHost` function pointers; suspend/`evm_resume` with `evm_yield` records; direct-threaded `evm_next` generated from one opcode table. |
| Host | `crates/evm-rt`: `abi.rs`, `keccak`, `merkle`, `machine` (`Machine::new(pool, codes, fetch, read, write, user, root)`, `set_mode`, `set_key`, `register_native`, `transact`), `precompiles`, `storage`, `page`, `thread`, `word`. `#![no_std]`. |
| Merkle | Leaf `keccak(0x01 ‖ address(20) ‖ code_len_be_u32 ‖ keccak(code))`; node `keccak(0x02 ‖ left ‖ right)`; odd node pairs with itself; proof `index_be_u32 ‖ n_be_u16 ‖ siblings`; `MAX_LEAVES 16`, `MAX_SIB 16`, `MAX_PROOF 6 + 16*32`; `verify`, `build`, `root_of`, `proof_of`. Modes: `Merkle`, `Custom`, `Both`. |
| Natives | A sentinel is code starting `FE 53 4E 54` + big-endian id; still Merkle-verified; id on the allowlist (`NATIVE_SLOTS 8`); `NativeFn(&NativeCtx, &mut [u8]) -> Result<usize, ()>`, `NativeCtx { caller, address, value, input, is_static }`. |
| Storage | External key `keccak("evm.slot.v1" ‖ address ‖ slot)`; record `0x00 ‖ plaintext` or `0x01 ‖ nonce ‖ ciphertext ‖ tag` (ChaCha20-Poly1305, AAD = address+slot); 24-slot cache; journal for revert. Past-window memory/code spill under `evm.mem.v1` / `evm.code.v1`. |
| Limits | `MAX_DEPTH 4`, `STACK_WORDS 128`, `MEM_BYTES 8192` (logical 65536), `RET_BYTES 2048`, `MAX_CODE 24576`, `CODE_WINDOW 4096`, `CODE_SLOTS 6`, `SLOT_CACHE 24`, `LOG_SLOTS 8`, statuses `ST_OK..ST_PENDING` and `YIELD_*`. No gas meter. |
| Image | `crates/evm-fw` builds a **QEMU MPS2-AN385** image linked at 0 (`memory.x`), tested by `scripts/qemu.sh`; suites and Solidity fixtures are compiled in. `link/rp2040.x` is the real board map (flash `0x10000000` 2048K, RAM `0x20000000` 264K, stack 48K) but nothing builds or boots it; no boot2. |
| RAM | `ExecPool` 72,816 B + `CodeArena` 24,576 B + stack 49,152 B + `HEAP_MEM` 65,536 B = 212,080 B of 270,336 B. The heap is initialised and **never allocated from**. |
| Build | `evm-build` writes a Solidity pin library and, with Solar behind the `solar` feature, runtime bytecode + `ROOT.bin`. Fixtures: 10 solc leaves, `ROOT.bin` checked at boot against `fixture_root()`; `build.rs` AOT-compiles **every** fixture blob beside its hash. |
| Sketches | `rp235x.md`, `hardware-coroutines.md`, `native-integrations.md`, `optimization.md`, `formal-models.md`, `cryptography.md`. |
| Proof branch (not used here) | `feat/lean-proofs`: Rust 1.100.1, Hax extraction, Lean packages. |

### 1.3 The gap

| Wedgie needs | This repo has | Gap |
| --- | --- | --- |
| Boot a real Pico | A QEMU image at address 0 | boot2, linker map, clocks, panic path, watchdog flags |
| Screen, keys, chip, power, USB | none | every driver (primitives) |
| A UI and its looks | none | system contracts + canvas primitives |
| Persistent saves + installs | an in-image QEMU `World` (16 code entries, 80 storage entries) | a flash store |
| Signing | a Merkle root compiled in | XMSS/WOTS+C scheme, two roots, install protocol, rollback |
| An app model and privilege boundary | contracts called by the suite | system/app split, `msg.sender` gate, grants |
| Porting the shelf | none | transpiler + agent skill + ports |
| Host tools | `evm-drive` + QEMU specs | root builder, signer, `wedgie.py`-compatible CLI, simulator |

---

## 2. Design

### 2.1 Layers

```text
 ┌─────────────────────────────────────────────────────────────────────┐
 │ APP CONTRACTS         app root · byte interpreter only · no native  │
 │  (games, tools, Safe Signer …)  reach capabilities via system calls  │
 └──────────────────────────┬──────────────────────────────────────────┘
                            │ CALL to a system contract (msg.sender = app)
 ┌──────────────────────────▼──────────────────────────────────────────┐
 │ SYSTEM CONTRACTS      system root · AOT-threaded · the only callers  │
 │  ui + styles · keys state · chip protocols · installer · registry ·  │
 │  xmss verify · saves service · privilege checks (msg.sender, grants) │
 └──────────────────────────┬──────────────────────────────────────────┘
                            │ NativeFn (sentinel) — caller must be system
 ┌──────────────────────────▼──────────────────────────────────────────┐
 │ RUST PRIMITIVES       capabilities only: draw primitives, keys scan, │
 │  framebuffer + palette · i2c xfer · rng · sha256 · flash r/w · tick  │
 └──────────────────────────┬──────────────────────────────────────────┘
                            │
 ┌──────────────────────────▼──────────────────────────────────────────┐
 │ embassy executor · RP2040 · boot2 · drivers' registers              │
 └─────────────────────────────────────────────────────────────────────┘
```

Two rules keep it honest:

1. **Rust has capabilities; EVM has logic.** A native moves bytes, pixels, or register values and nothing else. No layout, no timeout, no state machine, no policy. Any "should this be allowed?" question is answered in a system contract.
2. **A native call is the only yield point.** The interpreter runs until it calls a native or returns. A native that must wait (a key press, a flash write, an I2C read, a delay) parks the frame with the existing `ST_PENDING` / `evm_yield` machinery and returns to the executor. An app's frame loop returns through its own entry and the host re-enters it; an app that never calls a native starves USB (documented, as the wedgie's `time.sleep_ms` rule is today).

### 2.2 System contracts and app contracts

**Addresses: content-addressed, CREATE2 from the zero address.**

Every contract's address is its content address, the Ethereum `CREATE2` address of deploying from the zero address with the zero salt: `keccak(0xff ‖ 0x00…00 ‖ salt(32) ‖ keccak(init_code))[12..32]`. System contracts and apps use the **same** scheme; the address is the hash of the bytes that run there, and the Merkle leaf commits to the same hash (section 2.3), so the address, the proof and the code are one statement. The salt changes only for duplicates: a second deploy of the same init code gets the next salt (`0`, then `1`, …), never a reused address with different code.

The registry maps a *name* to its address (`sys_name("ui")`, `app_name("snake", 0)` → the contract's content address); `ui`, `style.classic` etc. are names, not addresses. Changing a system contract changes its address and the system root, so a switch to a new system set is a new root, not a mutation in place; the supervisor reads the new addresses from the new registry. The compile-time system-caller table (below) is therefore the set of content addresses of the system contracts compiled in this image.

This also applies beyond this plan: in this repository and any project that deploys embedded code, a contract address is derived from its code (CREATE2, zero deployer, zero salt by default; salt only for duplicates), never from a name hash or a nonce.

**Roots and the address.** The Merkle leaf commits to `keccak(code)`; the CREATE2 address is derived from the same `keccak(init_code)` (with the initialisers the deploy actually runs, so the pinned hash is the runtime's and the address is the deployment's). `Machine` carries two roots (section 2.3) and the resolver picks the tree by the deployed address: a system address (from the compiled-in table of system content addresses) is verified against the system root, any other against the app root (or a developer-mode app's own dev tree, below). The system root and its contracts are embedded in the image (compiled at build time, AOT-threaded); the app root is the stored active root from the signed app release.

**Privilege: `msg.sender`, checked at the native boundary.**

- `NativeCtx.caller` is the EVM caller of the native's sentinel frame. The dispatcher accepts a native call only when the caller is in the **compile-time table of system contract addresses** (their content addresses). An app cannot forge that: the interpreter sets `msg.sender` to the caller's own address, and an app address is not in the table (a content address cannot collide without breaking keccak). So no app ever reaches a primitive directly.
- An app calls a system contract's public entry point. That contract checks `msg.sender` against what the entry point is for:
  - **app-facing** entry points (the UI calls, the app's saves service, key reads, the chip gateway) accept any app address and look the app up in the registry for its grants. **Grants are read from the app's own signed manifest**: the manifest is part of the app's Merkle tree, the registry holds its hash, the device opens it and parses it, and every grant in it is put to the person as a question — the same path for a release app and for a developer-mode app (section 2.2.1);
  - **system-only** entry points (install, root switch, settings, style selection, privilege check) require `msg.sender` to be a system address (or a named system contract) and revert otherwise.
- `STATICCALL` is honoured as the EVM defines it; a static frame cannot write.
- Apps cannot call other apps' contracts: the resolver refuses an app-root call whose address is not in the same app's manifest list (the registry names the address set per app). Apps may call only their own helpers and system entry points.

### 2.2.1 The app manifest: contract hashes and grants

**One manifest per app, inside the app's own signed tree.** It carries the identity and the requests:

```json
{
  "mod": "snake", "name": "Snake", "entry": "run", "style": "wedge",
  "code": [{"addr": "0x<create2>", "hash": "0x…"}, {"addr": "0x<create2>", "hash": "0x…"}],
  "assets": [{"name": "snake_art.bin", "hash": "0x…"}],
  "grants": ["chipuse", "usb", "net:chain", "net:api.coinbase.com"],
  "dev": ["root.overwrite", "style.set", "settings.write"]
}
```

- **Contract hashes and addresses.** `code` names every contract address the app may run and the hash of its bytes. The address is the CREATE2 content address of the code (section 2.2), so the two fields are redundant on purpose: the device recomputes the address and the hash from the bytes it received and refuses any mismatch, and the registry stores both. A contract whose hash is not in the manifest, or whose bytes do not match the address, is not an app contract.
- **Grants.** An open list of grant strings, versioned with the manifest format: `chipuse` (the secure chip and which slots), `usb`, `net:<host>` / `net:chain`, `style.set`, and a capability mask for anything finer. `dev` lists the lower-level controls a developer-mode app asks for (below). The device opens the manifest, parses the grants, and **asks the person** with the grant names read out of the manifest, not from the host's label (section 3 invariant 2).
- **The manifest is the thing that is signed.** For a release app the manifest is part of the app bundle tree (leaf `0x03` commits to its hash) and the app list's XMSS signature covers that root. For a developer-mode app there is no signature: the same manifest is shown on the developer-mode screen and the grants are asked the same way. No separate `chipuse` field outside the manifest — the manifest is the single source of grants.

**Developer mode.** Installing a developer-mode app always requires consent (the red screen, green held 3 s; section 2.3), and consent covers the manifest's grants: a developer-mode app can be given **any** grant the manifest asks for, including `chipuse`, `usb`, `net`, style changes and — as a developer's device — the **lower-level controls**: replacing the app root, replacing the style, reading the store directly, changing settings. A developer-mode app can technically overwrite the roots; that is fine, the person consented, and it is precisely why the release path is separate: a release app is confined by the sandbox and cannot do any of it. Signing can therefore be **dropped in the future** without losing the sandbox — the special grants an unsigned app gets still go through the same manifest-and-question path. Until then, an unsigned app stays marked (red border) until a signed app set replaces the root.

### 2.2.2 System contracts to write

| Contract | What it is |
| --- | --- |
| `registry` | names → content addresses (system contracts, app contracts), app manifests (contract hashes + grants), app root + serial, active style, settings; the only writer is the installer |
| `ui` | `page`, `ask`, `progress`, `say`, `title`, `wrap`, `{g}{r}{k}`, `check`/`warn`/pulse, the question state machine (600 ms settle, 60 s timeout, hold, `sig` during the check, physical-only) — calls the active style |
| `style.*` | one contract (or library) per style: `classic`, `mono`, `terminal`, `paper`, `arcade`, and this project's **`wedge`** (section 2.5) |
| `canvas` | app-facing draw gateway: rect/text/blit/art/show/palette, grant-checked, forwards to primitives |
| `keys` | edge/hold state per caller, physical flag, the four-button ship chord timer |
| `chip.trustm`, `chip.atecc`, `chip` | the smart-card protocol in Solidity (APDU/T=1 framing, OIDs, session, error codes), the chip gate (grant check), RNG policy; primitives used: I2C transfer, tick |
| `xmss` | XMSS/WOTS+C verification over the SHA-256 precompile (`0x02`), plus the release-list parser |
| `installer` | the job protocol state machine: parse signed list → verify → proofs → files → commit; questions via `ui` |
| `saves` | the named-save sugar (storage is the EVM's own), the 32 KB floor, the `/saves` listing for the host |
| `power` | battery curve, idle timer policy, ship mode, corner overlay decision (the primitives are ADC/VBUS reads and the sleep call) |

### 2.3 App signing: XMSS over WOTS+C

**Hash-based, hash-verified.** No curve keys. The scheme is XMSS (RFC 8391) with the WOTS+ leaf replaced by **WOTS+C** (Hülsing, Kudinov, Ronen, Yogev, "SPHINCS+C", ePrint 2022/778; also used in the SHRINCS construction, 2024/1586): the Winternitz checksum is replaced by a **constant-sum encoding**. The signer grinds a counter `s` until the hash of `(s ‖ message)` maps to `len1` base-`w` digits summing to the fixed constant; the signer only signs constant-sum vectors, so raising one chain index forces lowering another and the forgery window the checksum used to close is closed by the sum. Consequences:

- no checksum chains: `len = len1` instead of `len1 + len2`;
- verification cost is **fixed** — `w − 1` steps per chain minus the fixed sum, so `len1·(w−1) − S` chain steps for every message, not "average 267 of 525";
- the signature is smaller for the same parameters.

**Parameters** (proposed; a subplan fixes them in one module):

| Parameter | Value | Note |
| --- | --- | --- |
| hash | SHA-256 | `F`, `PRF`, `H` per RFC 8391 §5.1 with ADRS; on device each is a call to precompile `0x02` (or one `sha256` batch primitive) |
| `n` | 32 bytes | 256-bit |
| `w` | 16 | `len1 = 8n / log2 w = 64` chains, no `len2` |
| constant sum `S` | 480 | `len1·(w−1)/2`; grinding a 2-byte counter gives ~92 tries expected, failure probability negligible |
| signature size | 64 × 32 = 2048 B + 2 B counter | |
| tree height `h` | 16 | 65,536 signatures per key; auth path 16 × 32 = 512 B; setup ~71 M hashes (minutes, host) |
| L-tree | WOTS pk → 1 leaf, 63 hashes | per RFC 8391 §4.1.5 |
| verification hash calls | ~480 chain steps × 2 + 63 + 16 ≈ 1,040 | measure; ~10 ms on RP2040 if ~10 µs/hash |
| state | the signer keeps the leaf index; never reuse | the device refuses a lower/equal `@serial`; the signer's index file is the release process's job |

If 65,536 releases are not enough, XMSS-MT (a two-level tree, RFC 8391 §4.2) keeps setup cheap; it is a parameter change at the same `xmss` contract, not a redesign.

**Two schemes, two keys, two roots.**

| | System | Apps |
| --- | --- | --- |
| key | one XMSS key, offline (release process) | one XMSS key, offline (app review) |
| signs | `wedgie-release 2` list: version, `@root` system code root, `@serial` | `wedgie-apps 1` list: `@root` app bundle root, `@serial`, and the `@app` lines carry each app's manifest hash, contract addresses and grants |
| device verifies | in the `xmss` system contract | same contract, separate public key constant |
| rollback | system serial in the superblock + optional Trust M counter | app serial in the superblock |
| the root it names | system code root — the image is checked against it at boot | app code root (the executable set) + app bundle root (files/manifests) |

**Release lists** (text, binary signature in a separate field, not hex in one line):

```text
wedgie-release 2
scheme xmss-wotsc-sha256
version 1.0.0
@root  <system code root hex>
@serial  N
```

```text
wedgie-apps 1
scheme xmss-wotsc-sha256
@root  <app bundle root hex>
@serial  N
@app  {"mod":"snake","name":"Snake","entry":"run","style":"wedge","manifest":"0x…","files":[...],"code":[{"addr":"0x…","hash":"0x…"}]}
```

**Trees** (this repository already has the binary Merkle tree: leaf `0x01`, node `0x02`, odd node self-paired, proof `index_be_u32 ‖ n_be_u16 ‖ siblings`; extend the leaf prefixes):

| Tree | Leaf | Committed by |
| --- | --- | --- |
| system code | `keccak(0x01 ‖ addr(20) ‖ len_be ‖ keccak(code))` (existing); `addr` is the CREATE2 content address | system root embedded in the image |
| app code | same leaf, different tree; `addr` is the CREATE2 content address | app code root stored in the superblock |
| app bundle (outer) | `keccak(0x03 ‖ app_addr(20) ‖ meta_hash ‖ file_root)` | app bundle root in the app list |
| app files (inner) | `keccak(0x04 ‖ len_be ‖ keccak(name) ‖ keccak(bytes))` | per app, inside the bundle tree |

**Why hash-based is the right fit here.** Verification is a few hundred hashes over public inputs (no secrets on the device beyond the compiled-in public keys), so it does not need the secure chip at all — the earlier P-256-in-chip fast path goes away with the curve. XMSS is stateful: one signature per leaf, and the signer must count. The device cannot enforce the signer's counting (a reused leaf is a signer bug, not a device bug), but it refuses replay by `@serial`, and the release process checks the index. This is the standard XMSS caveat and is written down in the threat model.

**Unsigned / developer-mode apps (unsigned for now).** No release list: the host sends the app's contracts, assets and its manifest; the installer builds that app's **dev tree** (its Merkle root), shows the red `DEVELOPER APP` screen listing the manifest's grants, and on a real green press (held 3 s) installs it under the dev root, marks it (red border) and records its grants. A developer-mode app may ask for **any** grant and for the `dev` controls (root overwrite, style set, store access, settings) — the same manifest-and-question path as a release app, and consent is the whole gate. The red overlay stays until a signed app set replaces them. Signing is not dropped yet; the design is that dropping it later costs nothing, because the sandbox and the manifest questions do the work and a developer-mode app's extra powers already need consent.

### 2.4 UI in EVM, primitives in Rust

**The look is Solidity.** `ui` and `style.*` are system contracts. `ui.ask` is the question state machine (settle, timeout, hold, `sig` during the check, physical-only keys), running in the EVM, reading `keys` and calling `canvas`. It is AOT-threaded, so it is fast; nothing about the look lives in Rust.

**Primitives** (natives, system-caller only):

- framebuffer: `fill`, `fill_rect`, `rect`, `line`, `hline`, `vline`, `ellipse`, `poly`, `text(x, y, bytes, colour, scale)`, `blit`, `scroll`, `art`, `present(y0, y1)`, `present_rect(x, y, w, h)`, `backlight(pct)`
- colour: `palette_set(index, r, g, b)` (0..255), `palette_default()`, nearest-colour lookup
- environment: `ticks_ms`, `keys_scan() -> mask` (one word of levels), `keys_physical()` (whether the last edge came from a pin or a USB press), `i2c_write/read`, `rng_bytes`, `sha256`, `adc_read`, `vbus`, `sleep_ms`/`sleep_until`
- store: `flash_read`, `flash_write`, `flash_erase` (or a small block API)

**More colours than the wedgie had.** The wedgie core used a 4-bit palette (16 colours, 29 KB) to fit the RP2040. This firmware's EVM UI chooses colours by RGB; the framebuffer becomes **8-bit indexed: 256 colours**, 240×240 = 57,600 B, with a 256 × RGB565 palette set by EVM. That fits the RAM budget (section 2.7) and makes the style system free to use any colour, not a 16-entry table. The 128x64 OLED (`mono`) uses the same framebuffer path with a threshold map.

**Styles** (each a system contract/library rendering the same semantic calls):

- `classic` — the wedgie.dev look exactly (white, INK, green yes bar, red no bar, waistband stripes, 8×8 font)
- `mono` — 1-bit, 128x64 OLED (replaces `small.py`: the only style that `supports()` 128x64)
- `terminal` — green on black, prompt, scanline
- `paper` — light ground, dotted rules, no stripes
- `arcade` — chunky, bold, sticker-like
- **`wedge`** — this project's own (section 2.5)

**Rules stay mechanical.** `STYLE.md` (no button letters, Title Case names, palette names, one busy screen, no "…") becomes a check on the system contracts plus a golden-image test for each style × system screen.

**Overlays** (battery corner, red border, ship-mode off screen) are drawn by `ui` after the style, so a style cannot hide them.

#### 2.5 The custom style: `wedge`

| Part | `wedge` |
| --- | --- |
| Palette | near-black ground `#0d0f0e`, phosphor green `#22c452` accent, off-white `#fefefe` ink, amber `#ffdc00` warning, muted grey `#787b78`; any other colour from the 256 set |
| Header | full-bleed black bar with a diagonal cut on the right, title in ink, no waistband stripes |
| Yes / no | green filled bar (right), red outline bar (left); hold indicator as a green edge that grows across the yes bar |
| Progress | segmented bar (16 segments), step text in muted |
| Type | 8×8 font scaled 1/2/3, one-pixel shadow, numerals at scale 3 for amounts and versions |
| Monochrome | falls back to on/off with the header cut as a dithered wedge |

### 2.6 What changes in the product, honestly

- **No MicroPython, no REPL.** Every app is ported to EVM (section 2.8). "FULL CONTROL" disappears with the REPL; in its place is the developer-mode path (red screen, the manifest's grants listed, a red border while it is installed) and a boot-to-`no software` home. The screen-before-action and green-press rules are unchanged.
- **New protocol.** `wedgie-usb 2`: the JSON lines are new where the old ones described MicroPython behaviour (`hello` fields, `open` gone, `run` gone, `job` replaced by the new install sequence, `shot`/`press` unchanged in shape). The old P-256 `wedgie-release 1` firmware is not compatible, and this firmware refuses its lists. `wedgie.py` is forked in this repo (E1).
- **The chip is driven from EVM.** The Trust M's protocol is a system contract over an I2C transfer primitive. The chip's P-256 operations stay the chip's own; nothing on the firmware side needs a curve library for releases any more (a pure-Rust `p256` remains only for the chip check's host-side answer, or is dropped).
- **Fixtures dropped.** `fixtures/*.bin`, `ROOT.bin`, `tests/specs/`, `crates/evm-drive` and the fixture suites go. The QEMU image tests the interpreter with host tests and a small system-contract suite; AOT is compiled for system contracts only.
- **wedgie.dev** (the site, the virtual wedgie, the shelf) is outside this repository; the plan names what a host needs but does not rebuild the site.

### 2.7 RAM budget (RP2040, 264 KiB = 270,336 B)

| Item | `main` today | Proposed |
| --- | --- | --- |
| `ExecPool` | 72,816 | unchanged (consider `MAX_DEPTH` 4 → 2 by measurement) |
| `CodeArena` | 24,576 | unchanged |
| Stack | 49,152 | 32,768 after measuring the high-water mark |
| `HEAP_MEM` | 65,536 **unused** | **0** — remove it; static buffers only |
| Framebuffer (8-bit indexed) | — | 57,600 (+ 512 B palette) |
| `Machine` + journals | ≈20,000 (est.) | ≈20,000 |
| Primitives, USB buffers, fonts, tasks | — | budget 24,000 |
| **Headroom** | 58,256 before any UI | **≈38,000** |

Every phase checks the number; a boot-time free-RAM report joins `hello` (`ram`), and a link-time assert catches regressions. If 8-bit is tight, drop to 4-bit (28,800 B) with a 16-colour palette set by EVM — the styles only need `palette_set`, so the choice is one constant.

### 2.8 Porting the shelf

Everything is ported. Two tools:

1. **A baseline transpiler** (D2): MicroPython-subset Python → Solidity against the `wstd` library (D1). It handles what is mechanical: functions, `int`/`uint256` arithmetic, `bytes`/`bytearray`, lists, dicts → mappings, control flow, `lcd`/`ui`/`save`/`optiga` call mapping, string helpers, module structure → one or more contracts. It emits a report of everything it could not translate (viper blocks, closures, classes with inheritance, dynamic strings, metaprogramming, `time.sleep` pacing, `micropython` decorators).
2. **An agent skill** (D3, [agentskills.io](https://agentskills.io) format: a folder with `SKILL.md` — name, description, instructions — plus `scripts/`, `references/`, `assets/`): the procedure for the trickier parts — viper pixel loops → native-backed or precomputed table, sprite/art blobs, per-frame pacing, chip sessions and grants, save layout, the acceptance bar, and the rule that pixels go through host draw calls. The skill runs the transpiler, reads its report, and walks the agent through the manual work.

Port order (D2/D3): `welcome`, `buttons`, `keypad`, `g2048`, `blocks`, `blackjack`, `frog` are the baseline set; `grove`, `bunker`, `ethprice`, `clearsign`, `secret`, `safe`, `pqsafe`, `slhdsasafe` are the skill set. `net` (TLS) is a separate decision: the Trust M's TLS role becomes a system contract or the feature is dropped with a screen that says so.

### 2.9 Drivers (primitives)

All in Rust, `no_std`, static buffers, no allocation.

| Primitive group | Target | Notes from the wedgie core |
| --- | --- | --- |
| LCD | ST7789 240x240 SPI1 | DC 8, CS 9, SCK 10, MOSI 11, RST 12, BL 13; init and `0x36 0x70` rotation from `splash.py`; 62.5 MHz SPI (125 MHz peripheral clock); 8-bit indexed framebuffer; RGB565 conversion through the 256-entry palette; partial `present`; `art` RGB565 rows from flash; backlight PWM |
| OLED | SH1107 128x64 SPI1 | same pins; init from `oled.py`; 1-bit threshold |
| Keys | GPIO | 9 inputs, active low, pull-ups, scan to a bitmask; a `physical` flag; the wake press is swallowed |
| Secure chip | I2C0 GP4/GP5 | raw transfer primitive only; the Trust M/ATECC protocols are EVM (section 2.2) |
| RNG | RP2040 | `getrandbits`-equivalent primitive; the chip's TRNG is reached through the chip contract |
| Power | ADC GP29, VBUS GP24 | ADC and VBUS primitives; the curve and timer policy are the `power` contract |
| USB | USB device | CDC-ACM JSON lines + mass-storage WEDGIE drive; request parsing is EVM or Rust? The bytes are a capability; the protocol state is the `installer`/host-bridge contract (section 2.2) |
| Flash store | QSPI flash after the image | blob slots + KV, atomic commit, wear, flash-from-RAM; primitives: read/write/erase blocks |
| Clock | RP2040 | `embassy-time`; `ticks_ms` primitive |

---

## 3. Invariants this plan does not break

1. **The wedgie trusts nothing plugged into it.** Every host line is a request; the device decides. Host-supplied bytes are parsed by EVM contracts under the system root, never acted on by a primitive.
2. **The person knows exactly what they say yes to** — on the wedgie's own screen, worked out on the device, never from a host's label.
3. **Only a real green press answers a question.** Never a USB `press`. No press in the first 600 ms. One question at a time. A no holds.
4. **Nothing installs without the check ending first** (the XMSS verify runs while the question is up; the check mark or warning sign is shown; the yes is not live until it ends). A developer-mode app has no signature and is never marked "signed": its question is the red developer screen, and every grant in its manifest is named there; consent is the gate it cannot skip.
5. **An older release never goes back on** (`@serial`), and a job does one thing.
6. **Keys made in the secure chip never leave it.** An app without the `chipuse` grant cannot open it (a developer-mode app's `chipuse` is a grant the person said yes to on the red screen).
7. **Saves outlast installs and updates**, and are readable only with the device key (and never hold secrets).
8. **There is no menu.** One app, booted straight into; both grey buttons held at power-up starts without it.
9. **Everything is MIT.**

---

## 4. Workstreams and subplans

| # | Subplan | One line | Depends on |
| --- | --- | --- | --- |
| P0 | [p0-toolchain-bump.md](wedgie-tasks/p0-toolchain-bump.md) | Rust 1.85.0 → 1.100.1; clean rebuild; QEMU suite green | — |
| A1 | [a1-xmss-signing.md](wedgie-tasks/a1-xmss-signing.md) | WOTS+C + XMSS verify as a system contract; release lists; two keys; two code roots; rollback; key ceremony | P0 |
| A2 | [a2-install-protocol.md](wedgie-tasks/a2-install-protocol.md) | `wedgie-usb 2` job protocol; developer mode; registry; saves service | A1, B6 |
| B1 | [b1-board-bringup.md](wedgie-tasks/b1-board-bringup.md) | RP2040 image: boot2, linker map, clocks, executor, panic, flags, heap removal | P0 |
| B2 | [b2-display-primitives.md](wedgie-tasks/b2-display-primitives.md) | Canvas primitives: ST7789 8-bit indexed, SH1107, palette, partial present, art | B1 |
| B3 | [b3-input-primitive.md](wedgie-tasks/b3-input-primitive.md) | Key scan primitive, physical flag, wake-press swallow | B1 |
| B4 | [b4-chip-primitives.md](wedgie-tasks/b4-chip-primitives.md) | I2C transfer primitive, RNG, tick; the chip protocol is EVM (with C2) | B1 |
| B5 | [b5-power-usb-primitives.md](wedgie-tasks/b5-power-usb-primitives.md) | ADC/VBUS/sleep primitives; USB device transport + JSON line framing | B1 |
| B6 | [b6-flash-store.md](wedgie-tasks/b6-flash-store.md) | Flash store: blobs, KV, atomic commit, wear, roots and serial | B1 |
| C1 | [c1-ui-contracts.md](wedgie-tasks/c1-ui-contracts.md) | `ui` + `style.*` system contracts, six styles incl. `wedge`, overlays, golden images | B2, B3 |
| C2 | [c2-chip-contracts.md](wedgie-tasks/c2-chip-contracts.md) | Trust M + ATECC protocol contracts over the I2C primitive; chip gate | B4, C1 |
| D1 | [d1-app-abi.md](wedgie-tasks/d1-app-abi.md) | System/app split in the machine, native caller gate, app gateway, `wstd` library | A1, C1 |
| D2 | [d2-transpiler.md](wedgie-tasks/d2-transpiler.md) | Baseline Python→Solidity transpiler + the baseline ports | D1 |
| D3 | [d3-port-skill.md](wedgie-tasks/d3-port-skill.md) | agentskills.io skill for the tricky ports, and those ports | D2 |
| E1 | [e1-host-tools.md](wedgie-tasks/e1-host-tools.md) | XMSS keygen/signer, root/manifest builder, CLI, simulator | A1 |
| E2 | [e2-tests-and-gates.md](wedgie-tasks/e2-tests-and-gates.md) | Tests, golden images, memory gate, board probe, sign-time gate | all |

---

## 5. Sequencing

```text
Phase 0   P0 toolchain bump; decisions §7 closed                                  (days)
Phase 1   B1 a board boots the interpreter (no wedgie code yet)                    (1-2 weeks)
Phase 2   B6 store, B2 display, B3 keys, B4 I2C primitive, B5 USB transport       (2-3 weeks, parallel)
Phase 3   C1 UI contracts (classic first, then the others, then wedge)             (1-2 weeks)
          C2 chip protocol contracts
Phase 4   A1 XMSS verify contract + release lists + roots (parallel with 2-3)     (1-2 weeks)
Phase 5   A2 install protocol + dev installs + registry; D1 system/app split + ABI (2 weeks)
Phase 6   D2 transpiler + baseline app ports                                       (2 weeks)
Phase 7   D3 agent skill + tricky ports (grove, bunker, clearsign, safe, pq)       (per app)
Phase 8   E1 host tools, E2 gates, board probe, polish                             (ongoing)
```

Real dependencies: B2/B3/B4/B5 need B1; C1 needs B2+B3; C2 needs B4 and C1; D1 needs A1's roots and the native caller gate; A2 needs B6 and the store's roots; D2 needs D1; the XMSS contract needs only P0 and the SHA-256 precompile (it can be developed on the host first). Nothing here waits on the Lean proof stack.

---

## 6. Threat model and assumptions

1. **The XMSS public keys** (system and apps) compile into the firmware. The private keys never exist on a device; the signer's leaf-index state and its backup are the release process's responsibility (XMSS is stateful; a reused leaf is a break). The device enforces `@serial` monotonicity, not the signer's counting.
2. **The device key** for storage sealing: random, in flash. Saves are not secrets.
3. **The secure chip** is the key holder for apps (Trust M: KEY2/DATA[11] are Safe Signer's; others use KEY3/KEY4). Its two I2C wires are unencrypted and reachable from the spare STEMMA port (unchanged gap); the chip protocols are EVM, so the trust boundary is the system root, not Rust code.
4. **The interpreter and the six host ops** stay the boundary `docs/plans/state-machine-and-mpc.md` and `README.md` draw. No new proof claims here.
5. **The physical attacker** wins on RP2040 (BOOTSEL). RP2350 secure boot is a later option (`docs/sketches/rp235x.md`).
6. **The EVM has no gas meter.** Caps replace gas; an app that never calls a native starves I/O (documented). An instruction budget that parks the frame is an option.
7. **A style or a system contract is firmware.** A bug there is a firmware bug; the golden-image test and the style rules are the guard.

---

## 7. Decisions to confirm

| # | Decision | Proposed |
| --- | --- | --- |
| 1 | Where logic lives | EVM system contracts for UI, styles, chip protocols, installer, registry, signing check; Rust = capability primitives only |
| 1a | Contract addresses | Content-addressed: CREATE2 from the zero address with the zero salt; salt increments only for duplicate init code. System contracts and apps alike; names map to addresses in the registry. Repo convention (`AGENTS.md`) |
| 2 | Signing scheme | XMSS (RFC 8391) with WOTS+C (ePrint 2022/778) over SHA-256, `n=32`, `w=16`, `h=16`, distinct keys for system and apps; two independent schemes |
| 3 | Roots and privilege | System root embedded (AOT, native-call right); app root stored (bytecode only); natives check `ctx.caller` ∈ system table; apps reach capabilities through system entry points that check `msg.sender` + the grants in the app's own signed manifest; apps cannot call each other |
| 4 | Developer mode | Any grant the manifest asks for, shown on the red developer screen and consented to (green held 3 s); the `dev` controls (root overwrite, style set, store access, settings) are part of that consent; a developer-mode app may overwrite roots; marked (red border) until a signed set replaces it; signing can be dropped later because the sandbox and the manifest questions carry the security |
| 5 | Fixtures | Dropped (`fixtures/`, `ROOT.bin`, `tests/specs/`, `evm-drive` fixture suites); AOT for system contracts only |
| 6 | Toolchain | Bump `rust-toolchain.toml` 1.85.0 → 1.100.1 (same value as `feat/lean-proofs`, so the merge is trivial); embassy 0.10.0 family, `usb-device` 0.3.3, `usbd-serial` 0.2.2, `usbd-storage` 4.0, `embedded-hal` 1.0 |
| 7 | Colour | 8-bit indexed framebuffer (256 colours, 57,600 B) with a 256-entry RGB565 palette set by EVM; 4-bit/16-colour is the fallback if RAM is tight |
| 8 | Protocol | New `wedgie-usb 2`; release lists `wedgie-release 2` (system) and `wedgie-apps 1`; no compatibility with the MicroPython core's `wedgie-release 1` |
| 9 | Porting | Baseline transpiler (Python subset → Solidity) + agentskills.io skill for the hard parts; no MicroPython, no firmware built-ins for apps |
| 10 | Net/TLS | Deferred decision: a TLS system contract using the Trust M, or the feature dropped with an explicit screen |
| 11 | Heap | Remove the 64 KB `HEAP_MEM`; static buffers only |
| 12 | OLED | `mono` is the only style that supports 128x64; no `oled` flag file, the panel is configured at build time |

Open questions (subplans decide or ask): the exact XMSS parameter set and whether verification lives fully in EVM or calls a `sha256` batch primitive (A1); the list of system contract names and whether `registry` and `installer` are one contract (A2/D1); how much of the USB request parsing is EVM (B5/D1); the `net` decision (10); whether the WEDGIE drive is in phase 2 or later (B5).

---

## 8. Sources

- wedgie.dev: [skill.md](https://wedgie.dev/skill.md), [code.md](https://wedgie.dev/code.md), [build.md](https://wedgie.dev/build.md), [usb.md](https://wedgie.dev/usb.md), [security.md](https://wedgie.dev/security.md), [trustm.md](https://wedgie.dev/trustm.md), [virtual.md](https://wedgie.dev/virtual.md)
- wedgie-dev repository (`github.com/clawdbotatg/wedgie-dev`): `firmware/{wedgie,slot,job,ui,lcd,oled,small,splash,loader,power,shipmode,boot,main,tls,optiga,trustm,atecc,chipask,save}.py`, `tools/{sign,fw,release}.mjs`, `docs/{STYLE,APPS,SCREENS,PLAN-BOOT-MEMORY}.md`, `community.json`, `public/fw/manifest.json`
- This repository on `main`: `README.md`, `crates/evm-rt/src/{merkle,machine,storage,limits,abi}.rs`, `crates/evm-fw/{src/main.rs,asm/evm.S,memory.x}`, `link/rp2040.x`, `crates/evm-build`, `crates/evm-fw/build.rs`, `docs/sketches/{rp235x,hardware-coroutines,native-integrations,optimization}.md`, `docs/plans/state-machine-and-mpc.md`
- XMSS: RFC 8391 (<https://www.rfc-editor.org/rfc/rfc8391.html>); WOTS+C: Hülsing, Kudinov, Ronen, Yogev, "SPHINCS+C: Compressing SPHINCS+ With (Almost) No Cost", ePrint 2022/778 (<https://eprint.iacr.org/2022/778.pdf>); SHRINCS construction notes (<https://appliedpqc.io/blog-shrincs-construction.html>); Project Eleven, "WOTS+ vs WOTS+C" (<http://research.projecteleven.com/articles/wots-plus-c-winternitz-checksum>)
- Agent Skills: <https://agentskills.io/specification.md>
- Crates: embassy 0.10.0 family, `usb-device` 0.3.3 / `usbd-serial` 0.2.2 / `usbd-storage` 4.0.0, `embedded-hal` 1.0 — versions read from crates.io on 24 December 2026
- Hardware: Raspberry Pi Pico / Pico 2 datasheets, Waveshare Pico-LCD-1.3 and Pico-OLED-1.3 wikis (as recorded in `docs/sketches/rp235x.md` and wedgie.dev `build.md`)
