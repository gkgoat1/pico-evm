# KECCAKF1600 memory-aware reference agreement

## Delivered

- `crates/evm-ref/src/lib.rs` gains a separate `MemoryMachine` frame, leaving the
  original `Machine` and all existing opcode proofs unchanged. `step_f1600`
  takes the host's 200-byte result explicitly.
- Hax regeneration is reproducible: the baseline extraction was byte-identical
  before the change. `EvmRef/Extraction/{Types,Funs}.lean` is regenerated from
  the Rust source.
- `F1600Reference` proves checked layout/gas calculation, zero-fill growth, the
  200-byte write loop, and the complete success equation.
- `F1600Memory` proves pointwise array/list write equations, resize behavior,
  and fixed-array/model-byte conversion.
- `F1600Agreement` proves `MemoryFrameMatch` preservation for success, empty
  stack underflow, and insufficient gas. The model uses its draft `HEGOTA` gate;
  the reference device path remains native and unconditional.

## Scope and trust boundary

- The agreement is for the resident window: `offset + 200 ≤ 8192` and current
  memory size at most 8192. Within that bound, reference casts and gas
  arithmetic are exact.
- `hostBytes permuted = Keccak.permuteBytes (...)` is an explicit hypothesis.
  The proof covers stack, PC, gas, memory expansion, and writeback; it does not
  claim a functional correctness proof of the host `keccak::f1600` callback.
  Executable permutation vectors remain separately gated.
- Preparing the proof exposed a firmware bug: `evm_mexpand` used the exact end
  rather than the EVM word-rounded end. Commit `e4ab480` fixes it and adds QEMU
  regressions for one-byte `MSIZE` and F1600 at offset 1. Default, M4-only, and
  combined suites pass.

## Gated theorems

- `PicoEvm.F1600Reference.write_loop`
- `PicoEvm.F1600Reference.f1600_prepare_eq`
- `PicoEvm.F1600Reference.step_f1600_success`
- `PicoEvm.F1600Agreement.f1600_agreement`
- `PicoEvm.F1600Agreement.f1600_underflow_agreement`
- `PicoEvm.F1600Agreement.f1600_out_of_gas_agreement`

## Remaining

- Project the actual Thumb `op_keccakf` handler: frame-word loads, `pop1`,
  `evm_fit_u32`, `evm_mexpand`, `evm_in_low`, host `blx`, status routing, and
  `DONE`, then compose that projection with `f1600_agreement`.
- Prove or explicitly assume the host permutation implementation beyond the
  existing executable vectors. Do not silently turn the host hypothesis into a
  claimed host correctness theorem.
- Chain-gas measurement and unbounded-offset semantics remain separate from
  this resident-window agreement theorem.
