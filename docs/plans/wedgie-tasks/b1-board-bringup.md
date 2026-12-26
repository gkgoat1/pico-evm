# B1 — RP2040 board bring-up

## Where this sits

Phase 1. The firmware in `crates/evm-fw` is a QEMU MPS2-AN385 image linked at address 0. This brief makes the same image boot on a real RP2040 (Raspberry Pi Pico) and keeps an interpreter test as the acceptance run. No wedgie UI, no install protocol, no system contracts yet: a board that boots and runs the interpreter is the whole deliverable. P0 has already bumped the toolchain to 1.100.1.

## Read first

- `crates/evm-fw/src/main.rs` — `boot()`, `prod_boot()`, `#[entry]`, `HEAP_MEM`, the panic handler and `DefaultHandler`. The suite is behind `#[cfg(not(feature = "prod"))]`.
- `crates/evm-fw/memory.x` (QEMU, flash at 0, 1024K) vs `link/rp2040.x` (flash `0x10000000` 2048K, RAM `0x20000000` 264K, `_stack_size = 48K`). The README states neither image includes the RP2040 boot2 stage.
- `.cargo/config.toml` — the `thumbv6m-none-eabi` runner is QEMU; do not break it. A board runner (probe-rs or a UF2 copy) is a new alias.
- `docs/sketches/hardware-coroutines.md` "One board slice": the Pico pin list, the 2048K linker window, the flash store offset after a link-time end symbol, `embassy-rp` 0.10.0.
- `docs/sketches/rp235x.md` for the Pico 2 option (keep the build target-agnostic where cheap; do not build an RP2350 image in this brief).
- `crates/evm-fw/build.rs` — assembles `asm/evm.S`, `asm/arith.S` with `arm-none-eabi-gcc -mcpu=cortex-m0plus -mthumb` and generates the AOT tables. The fixtures are dropped (see `wedgie-tasks/README.md`); the AOT table will come from system-contract blobs instead (D1), so do not preserve the fixture scan here.

## What to build

1. **boot2 stage.** Add the 256-byte second-stage bootloader for the Pico's W25Q080 flash. Two acceptable routes: (a) take `rp2040-boot2` 0.3 (already a dependency of `embassy-rp` 0.10.0) and emit it through a small `build.rs` step that produces a `.bin` padded to 256 bytes before the vector table; or (b) use `embassy-rp`'s `boot2-w25q080` feature and its linker integration. Whichever is chosen, the output artifact is a single padded `.bin` and a `.uf2` (the bootrom accepts both; the UF2 is what a person drags to the RPI-RP2 drive).
2. **Linker.** Make `link/rp2040.x` the real map: flash `0x10000000` with the boot2 at the front, vector table, `.text`, `.rodata`, `.data`/`.bss` in RAM, and an explicit end symbol (`_image_end`, 4-byte aligned) that the store (B6) will sit behind. Add `.stack` explicitly if `cortex-m-rt`'s default is not 8-byte aligned. Assert at link time that RAM use ≤ 264K and flash use ≤ the flash size. Drop `crates/evm-fw/memory.x` from the board path (keep it for QEMU).
3. **Clocks.** The wedgie core runs the chip at 125 MHz so SPI1 can reach 62.5 MHz (`firmware/lcd.py` comment: 150 MHz is slower for the screen). Use `embassy-rp`'s `clocks` setup with `sys_clk = 125 MHz`; verify the SPI ceiling in B2.
4. **Executor.** Add `embassy-executor` 0.10.0 with `executor-thread`, the `embassy-rp` time driver (`time-driver`), and `critical-section-impl`. Start with one task: the EVM suite (`#[embassy_executor::task]`), and the boot path waiting on it. Document the one-executor, no-fiber shape from `state-machine-and-mpc.md` §1: an embassy task is stackless, and the interpreter's yields are `ST_PENDING` records, not `.await` inside Thumb.
5. **Panic and faults.** Replace the semihosting exits in `crates/evm-fw/src/main.rs` for the board: `hprintln!` and `debug::exit` are QEMU-only. A `PanicInfo` screenshot or UART0 line; a HardFault handler that writes a record (PC, LR, fault flags) to a reserved word in RAM that survives a reset (or to the store) and then resets. Semihosting stays behind `feature = "qemu"` (or the existing non-`prod` split) so `scripts/qemu.sh` still prints `ok`.
6. **Watchdog scratch flags.** The wedgie core keeps a handful of flags in the RP2040 watchdog scratch registers (`0x40058000 + 0x0C`, `0x40058000 + 0x18`; on RP2350 `0x400D8000`): "an install's last restart", "cold boot" and the ship-mode handshake (`boot.py`, `wedgie.py`). Put the register base behind a `Board` trait so B5 and A2 can use the same flags, and define the bit assignments in one place (where they cross a reflash from the MicroPython core, keep its meanings).
7. **Heap removal.** `HEAP_MEM` is 64 KiB initialised and never allocated from on `main`. Remove it from the board image and record the freed RAM. Keep the host build able to compile the QEMU image as it is.
8. **Board runner.** Add `.cargo/config.toml` aliases: `cargo rp` (build the board image), `cargo rp-uf2` (write the UF2), and optionally `cargo rp-flash` (probe-rs). Do not change the QEMU runner.

## Checks

- `scripts/qemu.sh` still prints `ok` and exits 0 (the QEMU image is untouched).
- `cargo build --release -p evm-fw --target thumbv6m-none-eabi` (QEMU) and the board build (`--features board` or a new bin target, your call) both link; the linker assert reports the RAM and flash sizes.
- On hardware (or a QEMU RP2040 model if you have one): the board prints the suite's `ok` over UART0 (GP0/GP1, 115200) or flashes an LED pattern for pass/fail. Record which in the commit message.
- `cargo test -p evm-rt --test host` unchanged.

## Risks and notes

- `embassy-rp` 0.10.0 and `embassy-executor` 0.10.0 are edition 2024 and pull `rp-pac` 7. P0 has the toolchain at 1.100.1, which they build on.
- `cortex-m-rt` 0.7.7 is what `embassy-rp` 0.10.0 accepts; do not add a second version.
- Semihosting and `embedded-alloc` become QEMU-only dependencies.
- The board has 2 MB flash on the standard Pico; the case is made for a 2 MB pink Pico. A Pico 2 is a separate target (2 MB internal or 4 MB external): leave the config parameterized by a `flash_size` constant.
