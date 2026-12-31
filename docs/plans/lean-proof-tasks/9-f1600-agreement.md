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
- `ThumbF1600` projects `pop1`, fit/decode, scratch+224 offset store/reload,
  resident and paged expansion, low-window checks, host writeback, all status
  routes, and `DONE`. `body_agrees` composes the initial-frame body with
  `step_f1600_success`; `handler_success` composes a proved body/reference step
  with the continuation, and `handler_underflow` joins EvmSpec, reference,
  Thumb status 3, and the halt exit in one theorem.

## Scope and trust boundary

- The agreement is for the resident window: `offset + 200 ≤ 8192` and current
  memory size at most 8192. Within that bound, reference casts and gas
  arithmetic are exact. The Thumb proof uses explicit `PopLayout`/`BodyLayout`
  disjointness for stack, scratch, frame words, and active EVM memory.
- The native Thumb handler is unmetered. Gas remains in `F1600Agreement`; no
  gas effect is invented for the device handler. Frame cap/length/base values
  and host callback results are explicit parameters at this proof layer.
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
- `PicoEvm.ThumbF1600.popWordStore_success`
- `PicoEvm.ThumbF1600.mexpand_resident_agrees`
- `PicoEvm.ThumbF1600.hostWrite_agrees`
- `PicoEvm.ThumbF1600.bodyAfterPop_agrees`
- `PicoEvm.ThumbF1600.body_agrees`
- `PicoEvm.ThumbF1600.handler_success`
- `PicoEvm.ThumbF1600.handler_error`
- `PicoEvm.ThumbF1600.handler_underflow`
- `PicoEvm.ThumbF1600.bodyAfterPop_{fit,expand,inLow,host}_error`

## Remaining

- `ThumbF1600HandlerAgreement.f1600_handler_agreement` is the monolithic join
  of EvmSpec, the extracted reference, the Thumb body, `DONE`, and
  `MemoryFrameMatch`, gated alongside the layer theorems. Frame fields, host
  table entries, exit-read layouts, and the host callback contract remain
  explicit premises; handler-entry prologue and dispatch/fetch PC stay in
  `ThumbDispatch`/`ThumbReturn` as before.
- Host permutation correctness beyond the existing vectors remains separate.
- Prove or explicitly assume the host permutation implementation beyond the
  existing executable vectors. Do not silently turn the host hypothesis into a
  claimed host correctness theorem.
- Chain-gas measurement and unbounded-offset semantics remain separate from
  this resident-window agreement theorem.
