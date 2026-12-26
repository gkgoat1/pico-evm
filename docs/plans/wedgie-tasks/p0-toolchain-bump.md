# P0 — Toolchain bump

## Where this sits

Phase 0, before anything else. `main` pins Rust 1.85.0 (`rust-toolchain.toml`). The crates this plan needs (`embassy-rp`/`embassy-executor` 0.10.0, edition 2024; the XMSS/hash work's dependencies) want current stable, and the proof branch already moved the pin to 1.100.1. Take the same value so the two branches merge trivially.

## Read first

- `rust-toolchain.toml` (`channel = "1.85.0"`, `targets = ["thumbv6m-none-eabi"]`).
- `docs/plans/lean-proof-stack.md` §1 (on `feat/lean-proofs`): the compatibility checklist the first bump was executed against (never-type fallback, closure capture, `asm!` register validation, dependency drift, Solar's MSRV).
- `README.md` "Build and test" and `docs/plans/state-machine-and-mpc.md` §6 (the Solar `+stable` workaround).
- `Cargo.toml`, `Cargo.lock`.

## What to do

1. Set `channel = "1.100.1"` in `rust-toolchain.toml`; `rustup toolchain install 1.100.1`; keep the thumb target.
2. `cargo build` for the default members, then `cargo build --release -p evm-fw --target thumbv6m-none-eabi`; fix the lint/compile fallout (the proof branch saw only formatting and a MUL test addition in `machine.rs`/`main.rs`, so fallout should be small).
3. `cargo update` in small increments; run `cargo test -p evm-rt --test host` and `scripts/qemu.sh` after each.
4. If Solar is built here (`--features solar`), drop the `+stable` workaround; do not change the `solar-compiler` pin in this brief.
5. Record the new pin in the README build section.

## Checks

- `cargo test -p evm-rt --test host` passes.
- `scripts/qemu.sh` prints `ok` and exits 0.
- `git diff --stat` touches only the toolchain, the lock, and whatever lint fixes the bump needs.
