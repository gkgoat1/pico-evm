# Sketches

These notes are ideas for any later agent. They are not decisions, and they are not a backlog that anyone has accepted. Each file records what public sources said on 7 December 2026 and one shape of work that fits this repository.

| Sketch | What it is about |
| --- | --- |
| [formal-models.md](formal-models.md) | Lean and the other public models of ARM, Hax extraction, and an equivalence argument against a Rust baseline that does not exist in the tree yet |
| [optimization.md](optimization.md) | Direct threading of the existing handlers, and why emitting native machine code is a poor fit |
| [rp235x.md](rp235x.md) | RP2350 / Pico 2, Cortex-M33 and Hazard3 RISC-V, and a second interpreter backend |
| [native-integrations.md](native-integrations.md) | Using `evm-rt` as a library, a native-contract ABI, a build script, and a skill an agent could follow |
| [hardware-coroutines.md](hardware-coroutines.md) | A Pico board slice, and a stackful fiber so `evm_exec` can wait inside embassy |
| [cryptography.md](cryptography.md) | Swappable precompiles, RustCrypto constant-time claims, the RP2350 SHA-256 block, and FHE that does not fit this chip |
