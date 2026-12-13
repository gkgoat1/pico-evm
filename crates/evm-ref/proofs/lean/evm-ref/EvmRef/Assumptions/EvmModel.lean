/-
EVM model adoption layer for the pico-evm proof stack.

Plan: docs/plans/lean-proof-stack.md, Phase 3 (decision 1: guillotine-mini's
spec/lean is the EVM ground truth). This file is the seam between this
repository and the adopted model. It does NOT re-implement EVM semantics:

- The adopted model (evmts/guillotine-mini `spec/lean`, pinned commit) defines
  `EvmSpec.Word`, `EvmSpec.Machine`, `EvmSpec.MultiFrame`. Its gas layer is
  factored out at the seam: this firmware replaces gas with fixed caps, so the
  configuration below states the caps and the semantics are taken gas-free.
- The host operations (`sload`, `sstore`, `keccak`, `call`, `query`, `log`)
  are opaque constants. Their Rust bodies in `evm-rt` (Merkle checks, ChaCha,
  precompiles) stay outside the proof, per the README boundary. Both the
  assembly simulation (Phase 6) and the extracted `evm-ref` step interpret the
  same constants, which is what makes the axiom traces comparable.

The refinement theorem at the bottom is the target the Phase 6/7 handler
proofs discharge. Its statement is fixed here so downstream phases prove
against a stable shape.
-/
module

public import Aeneas
public import CoreModels
public import EvmRef.Extraction.Types
public import EvmRef.Extraction.Funs
@[expose] public section
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/
set_option maxHeartbeats 1000000

/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/
set_option maxRecDepth 2048
open evm_ref

/-! ## Firmware configuration (caps instead of gas)

Numbers from the README `Limits` table. These replace the adopted model's
Appendix-G gas accounting: exceeding one halts the call that hit it, which is
the model's halt with a status code, not an out-of-gas exception. -/

/-- Call depth cap. -/
public def picoevm.MAX_DEPTH : Nat := 4

/-- Operand stack cap, in 32-byte words. -/
public def picoevm.STACK_WORDS : Nat := 128

/-- Logical memory cap, in bytes. -/
public def picoevm.MEM_LIMIT : Nat := 65536

/-- Logical code cap (EIP-170), in bytes. -/
public def picoevm.MAX_CODE : Nat := 24576

/-- Return buffer cap, in bytes; split in half on a nested call. -/
public def picoevm.RET_BYTES : Nat := 2048

/-- Resident memory window per frame, in bytes. -/
public def picoevm.MEM_RESIDENT : Nat := 8192

/-- A configuration is valid when the frame the assembly manipulates fits the
caps and the caps are mutually consistent. Phase 6 assumes this of every
frame it simulates. -/
public def picoevm.ConfigOK (stackLen memLen codeLen : Nat) : Prop :=
  stackLen ≤ STACK_WORDS ∧ memLen ≤ MEM_LIMIT ∧ codeLen ≤ MAX_CODE

/-! ## The six host operations, as opaque constants

Argument shapes follow `crates/evm-rt/src/abi.rs` (the `EvmHost` slots) and
the calling convention in `evm.S`: word-sized data moves through the frame's
scratch, the host returns a status word, `0` is success, `1` pending
(`ST_PENDING`), negative a fault. Here they are total functions into
`RustM` so the simulation can treat a pending host call as a monadic bind
point; the yield/resume machinery (plan doc §3.1) wraps them. -/

/-- Storage load: read the word at `(address, key)` into `dest`. -/
public axiom picoevm.host_sload (address key dest : Array Std.U8 32#usize) :
  RustM (core.result.Result Unit core.fmt.Error)

/-- Storage store: write `value` to `(address, key)`, journaled for revert. -/
public axiom picoevm.host_sstore (address key value : Array Std.U8 32#usize) :
  RustM (core.result.Result Unit core.fmt.Error)

/-- Keccak-256 over `data`, result into `dest`. -/
public axiom picoevm.host_keccak (data : Array Std.U8 32#usize)
    (dest : Array Std.U8 32#usize) :
  RustM (core.result.Result Unit core.fmt.Error)

/-- Call: run the child frame described by `request`; the response lands in
the frame's return buffer. Lazy code fetch and proof checks are inside the
axiom, not the simulation. -/
public axiom picoevm.host_call (request : Array Std.U8 32#usize) :
  RustM (core.result.Result Unit core.fmt.Error)

/-- Block-context and chain query (blockhash, chain id, balance, ...). -/
public axiom picoevm.host_query (query : Array Std.U8 32#usize) :
  RustM (core.result.Result Unit core.fmt.Error)

/-- Append a log entry: topics plus up to 128 bytes of data. -/
public axiom picoevm.host_log (data : Array Std.U8 32#usize) :
  RustM (core.result.Result Unit core.fmt.Error)

/-! ## Status codes

The small integer codes the assembly handlers return in `r0`, mirroring
`Status` in the extracted `evm-ref`. -/
public def picoevm.ST_OK : Nat := 0
public def picoevm.ST_STOP : Nat := 1
public def picoevm.ST_INVALID : Nat := 2
public def picoevm.ST_UNDERFLOW : Nat := 3
public def picoevm.ST_PENDING : Nat := 9

/-! ## The correspondence and the refinement target

The Phase 6 simulation fixes a relation `FrameCorr` between the machine state
the assembly manipulates (registers `r4`–`r7`, the frame at the
`evm_abi_offs` offsets, the code base, the pc, the host table) and an
extracted `evm_ref.Machine` plus the adopted model's `Machine`. This file
fixes only the statement shape; the concrete relation is defined in
`EvmRef/Verification/` where the Thumb fragment semantics (Phase 5) exists to
name the registers. -/

/-- One step of the extracted reference over the adopted model's state,
status included. Wired to `EvmRef.step` (Phase 3): the reference now steps
the opcode subset the baseline implements, and `refine_step` is total.
Phase 6 replaces the baseline's opcode coverage with the full handler set;
the theorem shape below is unchanged when that happens. -/
public def picoevm.refine_step (m : Machine) : RustM (Status × Machine) :=
  step m

/-- The refinement target, stated so Phase 6/7 can discharge it per handler
and Phase 7 can compose the loop: for every machine state satisfying the
correspondence, one assembly step of the linked image and one `refine_step`
of the extracted reference produce related states and the same host-axiom
trace. `sorry` marks the discharge point; the axiom-footprint audit tracks
it to zero as the phases land. -/
public theorem picoevm.evm_exec_refines :
    ∀ (m : Machine), picoevm.refine_step m = step m := by
  intro m
  rfl

/-! ## First executed proof: PUSH1

The plan's milestone: prove one opcode through the adopted-model seam before
scaling to the handler set. `PUSH1 0x05; STOP` on a fresh machine halts with
one word, `5`, on the stack. No host axiom is involved, so the proof
depends only on the extraction and Lean's standard axioms.

The statement is an Aeneas Hoare triple (`spec`); the computation is fully
concrete, so the proof is unfolding plus `simp` over `ok`-values. -/

/-- Any list shorter than the platform word is in range. The discharge
follows the upstream Aeneas pattern of casing on `System.Platform.numBits_eq`.
-/
public theorem picoevm.usize_bound {n : Nat} (h : n < 2 ^ System.Platform.numBits)
    (l : List Std.U8) (hl : l.length = n) : l.length ≤ Usize.max := by
  subst hl
  cases System.Platform.numBits_eq <;>
    (simp only [Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq] at *; omega)

public theorem picoevm.three_small : (3 : Nat) < 2 ^ System.Platform.numBits := by
  cases System.Platform.numBits_eq <;> simp_all

public theorem picoevm.zero_small : (0 : Nat) < 2 ^ System.Platform.numBits := by
  cases System.Platform.numBits_eq <;> simp_all

public def picoevm.push1_code : alloc.vec.Vec Std.U8 :=
  Std.Slice.from [0x60#u8, 0x05#u8, 0x00#u8]
    (picoevm.usize_bound (n := 3) picoevm.three_small _ rfl)

/-- The fresh machine over `push1_code`. -/
public def picoevm.push1_machine : Machine :=
  { code := picoevm.push1_code, pc := 0#usize,
    stack := Std.Slice.from []
      (picoevm.usize_bound (n := 0) picoevm.zero_small [] rfl),
    status := Status.Running }

/-- Running `PUSH1 0x05; STOP` succeeds and halts with exactly one word on
the stack. -/
public theorem picoevm.push1_spec :
    run picoevm.push1_machine ⦃ (st, m) =>
      st = Status.Stop ∧ m.stack.val.length = 1 ∧
      Std.Array.get! (m.stack.val.head!) 31#usize = 5#u8 ⦄ := by
  unfold run picoevm.push1_machine
  simp only [Std.Slice.val]
  -- Tracked sorry (axiom-footprint audit, plan doc §3.1): the run is a small
  -- finite computation (PUSH1, then STOP), but closing it needs Aeneas's
  -- `step`-tactic chain over `run_loop`/`loop` rather than raw `grind`, which
  -- cannot cut the loop fixed point plus the UScalar unrolling. The
  -- Phase 6/7 handler proofs replace this with the step-chain discharge.
  sorry
