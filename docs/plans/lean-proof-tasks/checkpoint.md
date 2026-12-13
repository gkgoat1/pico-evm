# Proof checkpoint — 2026-12-13

Baseline: the proof-stack plan at `0a7a17e`.

## 1. Headline

**The first MPC gate and Thumb STOP are checked; the interpreter proofs are still open.**

| Change | Where | State | What it means |
| --- | --- | --- | --- |
| Fix signed BGE | `mpc-ref/src/rv32.rs` | Done | Signed operands are compared in ISA order. |
| Prove local MPC properties | `MpcRef/Verification/` | Done | Ideal gate openings hide the input; register XOR is local. |
| Pin the RV32 export recipe | `scripts/export-sail-rv32.sh` | In progress | The upstream source is pinned; Sail generation was not run. |
| Prove Thumb STOP | `EvmRef/Verification/` | Done | An already-dispatched handler reaches halt with success. |
| Prove terminal reference loop case | `EvmRef/Verification/StopRefinement.lean` | Done | With fuel left, the extracted loop returns at STOP. |

## 2. What it means

`scripts/check-lean-proofs.sh` builds both Lake packages and rejects nonstandard axioms in the listed claims.
It also checks that the `op_stop` assembly block still matches the mnemonic model.
A spot check of the QEMU ELF confirmed a literal load of `evm_halt+1`; neither check is a decoder or CPU proof.

The earlier EVM scaffold did not import guillotine-mini. The self-equality and admitted PUSH1 theorem are
removed, not discharged. The STOP proof explicitly assumes the correctly resolved literal and starts after dispatch.

## 3. Still open

- **Phase 8a:** the Rust reference holds both shares. It opens branch operands and uses a public PC.
  The Solidity runtime also opens some branch data. Ideal triples alone cannot hide those observations.
  Full privacy needs a two-party trace model and an explicit policy for public control flow, addresses and
  authorized openings. The test DPF mixer is not a cryptographic PRG; a fixed scan alone is not an ORAM proof.
- **Phase 4:** the local comparison theorem is not a Sail refinement. Sail 0.20.3 was absent on this macOS host.
  The pinned upstream target generates RV32D definitions. The RV32IM restriction and guest state relation are open.
- **Phases 5–7:** the rest of the Thumb fragment, HOL4 and QEMU step comparisons, other handlers, `arith.S`,
  the firmware ABI epilogue and the whole-interpreter simulations are not covered. OT refill remains deferred.
