# E2 — Tests and gates

## Where this sits

Phase 8 and continuous. The wedgie core's gate (`tools/sign.mjs` runs `tools/mpy.py --check` and the boot/memory gate; `tools/bootprobe.mjs` boots each shelf app on a virtual RP2040 and demands ≥ 16 KB free; `tools/boardprobe.py` is the one real-board run). This repository has `cargo test -p evm-rt --test host` and `scripts/qemu.sh`. This brief is the gate for the new core — and the removal of the fixture-based tests the plan drops.

## Read first

- `docs/PLAN-BOOT-MEMORY.md` and `docs/APPS.md` (Tests) in the wedgie-dev repo; `crates/evm-rt/tests/host.rs`; `crates/evm-fw/src/main.rs` (the QEMU suite, `boot`, `prod_boot`); `crates/evm-drive` (what it does now and why it goes); `tests/specs/*.spec`; `scripts/qemu.sh`.
- `docs/plans/wedgie-firmware.md` §2.3, §2.4, §2.6 (fixtures dropped, AOT for system contracts only), §2.7 (RAM), §3 (invariants), §5 (phases).
- `docs/plans/wedgie-tasks/README.md` ("What is dropped").

## What to build

1. **Drop the fixture scaffolding.** Remove `fixtures/*.bin`, `fixtures/ROOT.bin`, `tests/specs/`, the ten-leaf `fixtures` module in `crates/evm-rt/src/fixtures.rs`, the fixture suites in `crates/evm-fw/src/main.rs` (`op_suite`, `solidity`), and `crates/evm-drive`'s fixture path. `build.rs`'s AOT scan stops reading `fixtures/`. Keep the host tests (`cargo test -p evm-rt --test host`) — they test keccak, Merkle, storage, precompiles, words, native dispatch, and the interpreter's pending/yield cases through the Rust side; keep the interpreter's opcode coverage as host-built bytecode programs from a small `tests/programs` table rather than solc fixtures.
2. **The QEMU suite stays the per-change device gate**: the interpreter tests, the system-contract suite (below), the pending/resume and pipe cases. No wedgie drivers in the QEMU image (drivers are board-only behind `feature = "board"`).
3. **System-contract test harness**: a host EVM run of the system contracts (`ui`, `style.*`, `chip.*`, `xmss`, `installer`, `registry`, `saves`) with the fake primitives (E1's simulator) — each contract's state machine (C1's question matrix, A1's verify + tamper, A2's job paths, C2's gate) tested there; on device, a smoke run of the same scripts.
4. **Board probe** (`tools/boardprobe` or a Rust binary): the one real-board run, mirroring the wedgie's `docs/BOARD-TEST.md`: every start path (fresh flash, after an install, after a reset, with an app crashed at start), free RAM (stack high-water mark + static budget), free flash (≥ 32 KB), every key and diagonal, the screen test card, the chip's redoable checks (C2), the battery curve at two voltages, ship mode, a bug-report record. No secrets in the report.
5. **Memory gate**: link-time assert against 264 KiB minus the stack (plan §2.7), boot-time `hello`'s `ram`; a release build under a chosen headroom floor (say 8 KB) fails the build script. Record the stack high-water mark in the board probe.
6. **Golden images** (E1) in CI for every style × system screen; `classic` compared with the wedgie's own screenshots.
7. **Sign-time gate**: the signer (E1) refuses unless the builder's roots verify, the manifest validator passes, host tests + QEMU suite + system-contract harness pass, the board probe report is present where hardware is in the loop, and the golden images are current. Also: the signer's XMSS leaf index is fresh (never reused) and the serial is incremented.
8. **The invariants as tests** (§3): a virtual press cannot answer a question (B3+D1's physical flag), the check ends before a live yes (A1+C1), a lower serial is refused before the question (A1), a job does one thing (A2), the chip gate (C2), saves outlast an install (A2), no button letter in a drawn string (C1), fills close the app (C1), an app cannot call a native (D1's caller gate), an app cannot call another app (D1), the two roots do not cross-verify (A1). A rule that is not mechanically testable goes in `docs/` and the review checklist.

## Checks

- All gates green on a clean tree; a deliberately broken sample fails each gate (the negative tests are part of the brief).
- The report format is documented and contains no key material, no save contents.

## Risks and notes

- QEMU MPS2-AN385 does not model an RP2040 (different MPU, no ST7789, no I2C devices, no USB); it covers the interpreter, the host-call paths and the system contracts only. Do not claim board coverage from it — the board probe is the evidence.
- Linux/CI coverage: the only emulator here is QEMU; a QEMU RP2040 model or an RP2040-Pico machine may exist upstream — check before assuming. Do not substitute host behaviour for a board run (the repo's own rule on fail-closed prerequisites).
- This brief removes code the proof branch (`feat/lean-proofs`) may reference in prose; it does not touch `crates/evm-ref`, `crates/mpc-ref`, `crates/*/proofs/` or `scripts/check-lean-proofs.sh`.
