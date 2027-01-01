# Frozen ML-DSA device prototype

Source commit: `44a55fd`  
Git tag: `lwe-device-prototype-44a55fd`  
Git branch: `feat/lwe-device-prototype`

This directory preserves the whole-scheme Rust device prototype before the M4
PIC implementation began. It is a differential oracle and an instruction-level
reference, not the accepted EVM/PIC-core architecture.

- `evm-fw.elf`: exact release artifact built from the tagged source with
  `--features lwe-device` for `thumbv6m-none-eabi`.
- `evm-fw.disassembly.txt`: full `arm-none-eabi-objdump -d -C` output.
- `evm-fw.symbols.txt`: sorted symbols with sizes from `arm-none-eabi-nm`.
- `qemu.log`: passing MPS2-AN385 cortex-m3 run, including direct and sentinel
  sign/verify tests.
- `SHA256SUMS`: artifact integrity hashes.

Rebuild and compare with:

```sh
git switch --detach lwe-device-prototype-44a55fd
cargo build --release -p evm-fw --target thumbv6m-none-eabi --features lwe-device
arm-none-eabi-objdump -d -C target/thumbv6m-none-eabi/release/evm-fw
```

The workspace memory measurements and architecture caveat are in
`docs/plans/lwe-device-memory.md`. The M4 implementation plan is in
`docs/plans/lwe-m4-implementation.md`.
