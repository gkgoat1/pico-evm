import EvmSpec.Machine
import EvmRef.Verification.StopRefinement

/-! Bridge to the pinned guillotine-mini single-frame model. Gas, storage and
other fields not represented in `evm_ref.Machine` are not part of the relation.
This bridge covers in-bounds STOP and explicit INVALID; it does not identify
capped firmware execution with Ethereum transaction semantics. -/

open Aeneas.Std RustM

namespace PicoEvm.Guillotine

/-- Relate the bytecode and operand stack, with both stacks stored bottom-first. -/
def FrameMatch (m : evm_ref.Machine) (s : EvmSpec.State) : Prop :=
  s.pc = m.pc.val ∧
  s.code.toList = m.code.val.map (fun b => UInt8.ofNat b.val) ∧
  s.stack.toList = m.stack.val.map (fun w => BitVec.fromBEBytes (w.val.map U8.bv) |>.setWidth 256)

private theorem fetched_opcode (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hpc : m.pc.val < m.code.val.length) :
    s.code.getD s.pc 0 = UInt8.ofNat m.code.val[m.pc.val].val := by
  obtain ⟨hpcEq, hc, _⟩ := h
  have hget := congrArg (fun l : List UInt8 => l[s.pc]?) hc
  change s.code.toList[s.pc]? = (m.code.val.map (fun b => UInt8.ofNat b.val))[s.pc]? at hget
  rw [hpcEq, List.getElem?_map, List.getElem?_eq_getElem hpc] at hget
  rw [_root_.Array.getD_eq_getD_getElem?, ← _root_.Array.getElem?_toList, hpcEq, hget]
  rfl

/-- Both independent bytecode interpreters stop at STOP, without a gas or
stack-size precondition. The reference changes only its run status. -/
theorem stop_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 0#u8) :
    EvmSpec.step s = .ok (.stopped, s) ∧
    evm_ref.step m = ok (.Stop, { m with status := .Stop }) ∧
    FrameMatch { m with status := .Stop } s := by
  refine ⟨?_, StopRefinement.reference_stop m hrun hpc hop, h⟩
  have hbyte : s.code.getD s.pc 0 = 0 := by rw [fetched_opcode m s h hpc, hop]; rfl
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, pure, Except.pure]

/-- Explicit INVALID is an exceptional halt in the independent model and
sets the reference's invalid status. This does not cover native sentinels. -/
theorem invalid_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 254#u8) :
    EvmSpec.step s = .error .invalidOpcode ∧
    evm_ref.step m = ok (.Invalid, { m with status := .Invalid }) := by
  refine ⟨?_, StopRefinement.reference_invalid m hrun hpc hop⟩
  have hbyte : s.code.getD s.pc 0 = 254 := by rw [fetched_opcode m s h hpc, hop]; rfl
  simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.unsupportedOpcode]
  rfl

end PicoEvm.Guillotine
