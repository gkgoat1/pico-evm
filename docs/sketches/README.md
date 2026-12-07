# Sketches

These notes are the research record. The accepted direction is [docs/plans/state-machine-and-mpc.md](../plans/state-machine-and-mpc.md). Where a sketch still describes a fiber, on-device FHE, or `solc` as the build path, that sentence is historical. The plan replaces it.

| Sketch | What it is about |
| --- | --- |
| [formal-models.md](formal-models.md) | Public models of ARM, and the WIP Rust baselines a later model would be checked against |
| [optimization.md](optimization.md) | Direct threading of the existing handlers, and why emitting native machine code is a poor fit |
| [rp235x.md](rp235x.md) | RP2350 / Pico 2, Cortex-M33 and Hazard3 RISC-V, and a second interpreter backend |
| [native-integrations.md](native-integrations.md) | Using `evm-rt` as a library. The build path is `crates/evm-build` and Solar |
| [hardware-coroutines.md](hardware-coroutines.md) | Why a second stack does not fit. The chosen wait path is the pending-status state machine |
| [cryptography.md](cryptography.md) | Why FHE does not fit on this chip. The chosen path is the MPC guest |
