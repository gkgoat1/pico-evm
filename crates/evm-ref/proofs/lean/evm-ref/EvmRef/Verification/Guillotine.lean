import EvmSpec.Machine
import EvmRef.Verification.StopRefinement

/-! Bridge to the pinned guillotine-mini single-frame model. Gas, storage and
other fields not represented in `evm_ref.Machine` are not part of the relation.
This first bridge covers an in-bounds STOP; it does not identify capped firmware
execution with Ethereum transaction semantics. -/

open Aeneas.Std RustM

namespace PicoEvm.Guillotine

/-- Relate the bytecode and operand stack, with both stacks stored bottom-first. -/
def FrameMatch (m : evm_ref.Machine) (s : EvmSpec.State) : Prop :=
  s.pc = m.pc.val ∧
  s.code.toList = m.code.val.map (fun b => UInt8.ofNat b.val) ∧
  s.stack.toList = m.stack.val.map (fun w => BitVec.fromBEBytes (w.val.map U8.bv) |>.setWidth 256)

private theorem fetched_stop (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 0#u8) :
    s.code.getD s.pc 0 = 0 := by
  obtain ⟨hpcEq, hc, _⟩ := h
  have bound : s.pc < s.code.size := by
    rw [← Array.length_toList, hc, List.length_map, hpcEq]
    exact hpc
  have hget := congrArg (fun l : List UInt8 => l[s.pc]?) hc
  change s.code.toList[s.pc]? = (m.code.val.map (fun b => UInt8.ofNat b.val))[s.pc]? at hget
  rw [hpcEq, List.getElem?_map, List.getElem?_eq_getElem hpc, hop] at hget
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
  simp [EvmSpec.step, fetched_stop m s h hpc hop, EvmSpec.wordOpAvailable, pure, Except.pure]

end PicoEvm.Guillotine
