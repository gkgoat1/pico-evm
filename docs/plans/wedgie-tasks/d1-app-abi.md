# D1 — System/app split, native caller gate, app ABI, `wstd`

## Where this sits

Phase 5. Two roots (A1) give two privilege levels; this brief puts the separator into the machine and defines how an app reaches a capability. Every app is sandboxed: it can only call its own code and system contracts, and a native `NativeFn` is reachable only from a system contract address. The `wstd` Solidity library is what apps are written against.

## Read first

- `crates/evm-rt/src/machine.rs` — `NativeFn(&NativeCtx, &mut [u8]) -> Result<usize, ()>`, `NativeCtx { caller, address, value, input, is_static }`, `register_native(id, func)` (`NATIVE_SLOTS 8`), `classify` (sentinel `FE 53 4E 54` + id), `resolve`, `verify`, `run_native`, `Status::Pending`, `service_pending`, `resume_deepest`, `PendingIo`, `set_yield_reads`, `set_io_fulfill`; `limits.rs` (`YIELD_*`, `ST_PENDING`).
- `docs/sketches/native-integrations.md` — the native convention, the ABI-word proposal (`abi_word(input, sig, index)`, `keccak::selector`, `keccak::calldata`, `word::address_word`/`low_address`), the sentinel allowlist, the four checks.
- `crates/evm-fw/src/main.rs` — `native_add`, `native_pipe`, `run_native`, the sentinel addresses, how `transact` is called; `crates/evm-fw/build.rs` — the AOT table (system contracts only from now).
- `docs/plans/state-machine-and-mpc.md` §1 (pending status; the host ops boundary) — the proof boundary must not move.
- `docs/plans/wedgie-firmware.md` §2.1 (two rules), §2.2 (addresses, roots, `msg.sender` at the native boundary, the grants, apps cannot call each other), §3.
- A1 (the two roots), C1 (the system contracts and their entry points), C2.

## What to build

1. **Two roots in `Machine`.** `root` becomes `roots: { system, app }` (and a `dev` root, or the app root slot reused with an unsigned flag). `resolve()` maps an address to a tree: the system content addresses (CREATE2, zero deployer, zero salt — plan §2.2) verify against the system root; everything else against the app root. `verify()` consults the right root; `VerifyMode` stays for the host tests. Add `set_roots(system, apps)`. A helper function `create2_addr(init_code, salt) -> [u8; 20]` belongs beside the resolver so the installer, the registry and the tests use one implementation.
2. **The native caller gate.** `run_native` already sees `ctx.caller`. Accept the call only if `ctx.caller` is in the **compile-time table of system contract content addresses** (the CREATE2 addresses of the system contracts compiled into this image); otherwise `Status::Revert` (or `BadCode` — pick revert so an app's call fails cleanly). This is the whole sandbox at the native boundary: an app address is not in the table, and `msg.sender` is set by the interpreter, not by the app. Document it in `machine.rs` and test it.
3. **AOT for system contracts only.** `build.rs` scans the system-contract blobs (built by `evm-build` from `contracts/sys/*.sol`) for the AOT table, not `fixtures/`. An app contract is bytecode only; its interpreter path is the byte loop. (The threaded core stays for everything; the AOT stream table has an entry per system contract's hash.)
4. **App lifecycle.** Boot: read the registry (A2) → the active app's contract address (the app's CREATE2 content address) → `transact(zero, app_addr, selector("run()"), false)`. A return is "ended" (screen: name + ended; green restarts); a revert is the error screen with revert data if printable. Helpers: the app's **manifest** lists the app's contract addresses (each the CREATE2 content address of its bytes) and hashes; a `CALL` to one of them is allowed only when the target is in the same app's manifest set, its bytes hash to the manifest's hash, and the address is the one derived from those bytes (resolver check); anything else is refused. A contract whose hash or address is not in the manifest is not an app contract.
5. **The app gateway.** Apps call system contracts' public entry points (C1 `ui`, `canvas`, `keys`; A2 `saves`; C2 `chip`; D1 `clock`). Each entry point checks `msg.sender` (any app, plus the grants the device parsed from the app's **manifest** — read through the registry, which stores the manifest hash) for privileged ones. A developer-mode app's grants come from the same manifest; its `dev` controls let it reach the lower-level system-only entry points (root overwrite, style set, store access, settings) after the red developer screen's consent (plan §2.2.1). The selector/ABI conventions live in `wstd` (6).
6. **`wstd` Solidity library** (generated per app by E1's builder, or a shared import): typed helpers over the gateway — `ui.page(...)`, `ui.ask(...)`, `canvas.rect(...)`, `keys.pressed()` (bitmask), `save.store/load/delete/names`, `chip.random/sign/...`, `clock.ticksMs()` — plus the selector constants and return-data decoding. Checked Solidity, no `assembly`.
7. **Yield on wait.** A system contract entry that waits (C1's `ask` — 60 s, C2's chip I2C, A2's flash write, `clock`'s sleep) must park the frame with `ST_PENDING` and return to the executor, or the USB task and the power timer stop. Generalise `PendingIo` (one tag + one word today) to a small `PendingCall { native_id, caller, args }` record, or reuse `YIELD_*`; keep the `evm_rt` ABI and the six host ops unchanged. `transact` currently services a pending `SLOAD` inline; a waiting native has to leave `transact` and resume on the next poll — the one structural change in `machine.rs`, behind the existing enum shape so the proof boundary does not move.
8. **Caps and the interpreter.** No gas meter; caps stay. An app that never calls a native starves USB (documented, the replacement for the wedgie's `time.sleep_ms` rule); an instruction-budget yield is an option, not a requirement.

## Checks

- Host tests: a native called from a system address succeeds; from an app address reverts; `msg.sender` spoofing fails (an app cannot set the caller to a system address — the interpreter sets it); the two-root resolution by address; an app calling another app's contract is refused; a helper in the same app is allowed; a helper whose hash is not in the manifest is refused; a manifest grant checked (chipuse present/absent, a developer-mode `dev` control reaching a system-only entry point only when flagged).
- QEMU: the example `wstd` app draws a page, asks, stores/loads a save, prints the result; `ask` parks and a press resumes it.
- The existing interpreter suite (what remains after the fixtures go, E2) still prints `ok`; the ABI offsets unchanged.

## Risks and notes

- This is the security-critical brief: the native caller gate plus `msg.sender` at system entry points is the only thing between an app and, say, the chip or the installer. Write both gates with tests before any app runs. The manifest hash check is the third leg: a substituted contract must not pass.
- `NATIVE_SLOTS 8` is small for the capability groups; multiplex by selector inside a native (one id per group) as `native-integrations.md` proposes, or raise the const — measure first.
- Keep `native_add`/`native_pipe` working only if the fixture suite they serve survives the fixtures drop; otherwise renumber the wedgie ABI ids cleanly.
- The two roots make `Machine`'s constructor change; keep the host tests and the QEMU image building.
