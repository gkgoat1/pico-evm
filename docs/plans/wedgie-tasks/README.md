# Wedgie core tasks

Briefs for the plan in [../wedgie-firmware.md](../wedgie-firmware.md). Base: `main` at `a387708`. Each brief is self-contained for one agent: read the listed files first, make the smallest checkable change, run the listed checks, commit `[AI] …`.

The direction, in one line: **everything above the hardware is EVM** (system contracts for UI, styles, chip protocols, installer, registry, signing check; apps too), **Rust is capabilities only** (`NativeFn`s reachable only from system contracts), **signing is XMSS over WOTS+C** with separate system and app roots, **no MicroPython, no fixtures, AOT for system contracts only**, and the shelf is ported with a baseline transpiler plus an agentskills.io skill.

| # | Brief | Depends on | Done when |
| --- | --- | --- | --- |
| P0 | [p0-toolchain-bump.md](p0-toolchain-bump.md) | — | Rust 1.100.1; clean rebuild; QEMU suite green |
| B1 | [b1-board-bringup.md](b1-board-bringup.md) | P0 | `evm-fw` boots on a real Pico and the interpreter suite prints `ok` |
| B6 | [b6-flash-store.md](b6-flash-store.md) | B1 | Blobs + KV + roots + serials after the image, atomic commit, flash-from-RAM |
| B2 | [b2-display-primitives.md](b2-display-primitives.md) | B1 | Canvas primitives over an 8-bit indexed framebuffer; ST7789 240x240 and SH1107 128x64; test card |
| B3 | [b3-input-primitive.md](b3-input-primitive.md) | B1 | Key scan primitive (one word), physical flag, wake-press swallow |
| B4 | [b4-chip-primitives.md](b4-chip-primitives.md) | B1 | I2C transfer primitive, RNG, tick; the chip protocols are EVM (C2) |
| B5 | [b5-power-usb-primitives.md](b5-power-usb-primitives.md) | B1 | ADC/VBUS/sleep primitives; USB CDC + line framing + mass-storage transport |
| C1 | [c1-ui-contracts.md](c1-ui-contracts.md) | B2, B3 | `ui` + `style.*` system contracts; six styles incl. `wedge`; overlays; golden images |
| C2 | [c2-chip-contracts.md](c2-chip-contracts.md) | B4, C1 | Trust M and ATECC protocol contracts over the I2C primitive; the chip gate |
| A1 | [a1-xmss-signing.md](a1-xmss-signing.md) | P0 | WOTS+C + XMSS verify contract; release lists; two keys; two roots; rollback; key ceremony |
| A2 | [a2-install-protocol.md](a2-install-protocol.md) | A1, B6 | `wedgie-usb 2` jobs; dev installs; registry; saves service |
| D1 | [d1-app-abi.md](d1-app-abi.md) | A1, C1 | System/app split in the machine; native caller gate; app gateway; `wstd` library |
| D2 | [d2-transpiler.md](d2-transpiler.md) | D1 | Baseline Python-subset → Solidity transpiler + the baseline ports |
| D3 | [d3-port-skill.md](d3-port-skill.md) | D2 | agentskills.io skill for the tricky ports + those ports |
| E1 | [e1-host-tools.md](e1-host-tools.md) | A1 | XMSS keygen/signer, root/manifest builder, CLI, simulator |
| E2 | [e2-tests-and-gates.md](e2-tests-and-gates.md) | all | Tests, golden images, memory gate, board probe, sign-time gate |

## Reading order for an agent new to the repo

1. `README.md` (what `evm-rt` is and the caps)
2. `crates/evm-rt/src/limits.rs` (every bound), `machine.rs` public surface, `merkle.rs`
3. `crates/evm-fw/src/main.rs` (`boot`, `prod_boot`, the suites), `crates/evm-fw/build.rs` (AOT tables), `asm/evm.S` header comment
4. `docs/plans/state-machine-and-mpc.md` §§1, 4, 5 (yield, the six host ops, the pipe)
5. `docs/sketches/hardware-coroutines.md` (RP2040 pin slice and the flash store after the image), `rp235x.md` (Pico 2), `native-integrations.md` (the native convention and ABI words)
6. The wedgie sources named in the plan's sources section (they are the behaviour to match)

## Conventions every brief assumes

- `#![no_std]`, `no_alloc`: no `Vec`, no `Box`, no `alloc` crate in the firmware. Static buffers and fixed arrays.
- No floating point: RP2040 has no FPU.
- **Rust is capability only.** A primitive moves bytes, pixels or register values and makes no policy decision. Any "should this be allowed?" is a system contract's `msg.sender` check. A primitive reached from an app address must not happen — the dispatcher rejects a native call whose `ctx.caller` is not a system contract (content) address.
- **Contracts are content-addressed** (a repository convention, see `AGENTS.md`): `CREATE2` from the zero address with the zero salt — `keccak(0xff ‖ zero20 ‖ salt(32) ‖ keccak(init_code))[12..32]` — salt only for duplicates. Names map to addresses in the registry; a Merkle leaf's `addr` and the resolver's key are the content address.
- Spans of `unsafe` are small and justified; the interpreter ABI is `#[repr(C)]` and its offsets are checked (`check_abi`).
- A native that must wait parks the frame (`ST_PENDING`, `evm_yield`); it does not block the executor.
- System contracts are compiled by `evm-build` (Solar, checked Solidity, no `assembly`) and embedded in the image; app contracts are compiled the same way and installed as data.
- Nothing is committed until `cargo test -p evm-rt --test host` and the QEMU suite pass; a driver brief adds its own host test or simulator screenshot.
- Dialects: British spelling in prose (the wedgie docs use it: "colour", "grey"), `[AI]` commit prefix.

## What is dropped

`fixtures/*.bin`, `fixtures/ROOT.bin`, `tests/specs/`, `crates/evm-drive`'s fixture suites, the `fixtures` module's ten solc leaves, and AOT for anything but system contracts. `crates/evm-fw/build.rs` stops scanning `fixtures/` and compiles AOT streams from the system-contract blobs the build produces instead. The interpreter tests (`op_suite`, `solidity` fixtures) are replaced by host tests and a small system-contract suite (E2).

## Conflict map with the Lean branch

`feat/lean-proofs` (not the base) changed: `rust-toolchain.toml` (1.85.0 → 1.100.1), `crates/evm-rt/src/machine.rs` (formatting only, per `git diff main...feat/lean-proofs`), `crates/evm-fw/src/main.rs` (added MUL suite steps), `crates/evm-ref/src/lib.rs`, `crates/mpc-ref/*`, and added `docs/plans/lean-proof-stack.md`, `docs/proofs/`, `scripts/check-*.sh`, `crates/*/proofs/`. P0 takes the same toolchain value, so that file does not conflict. Nothing else in these briefs edits the proof-branch files.
