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

/-- JUMPDEST preserves the frame relation while advancing each bytecode PC.
The Ethereum side still charges gas; the Pico reference does not. -/
theorem jumpdest_agreement (m : evm_ref.Machine) (s : EvmSpec.State) (h : FrameMatch m s)
    (hrun : m.status = .Running) (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 91#u8) (hgas : EvmSpec.Gas.jumpdest ≤ s.gas) :
    let s' := { s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.jumpdest }
    ∃ pc' : Usize, EvmSpec.step s = .ok (.running, s') ∧
      evm_ref.step m = ok (.Running, { m with pc := pc' }) ∧
      FrameMatch { m with pc := pc' } s' := by
  have hwithin := m.code.property
  have hspec := Usize.add_bv_spec (x := m.pc) (y := 1#usize) (by scalar_tac)
  have hbyte : s.code.getD s.pc 0 = 91 := by rw [fetched_opcode m s h hpc, hop]; rfl
  have hstep (pc' : Usize) (hnext : m.pc + 1#usize = ok pc') (hval : pc'.val = m.pc.val + 1) :
      EvmSpec.step s = .ok (.running, { s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.jumpdest }) ∧
      evm_ref.step m = ok (.Running, { m with pc := pc' }) ∧
      FrameMatch { m with pc := pc' } { s with pc := s.pc + 1, gas := s.gas - EvmSpec.Gas.jumpdest } := by
    refine ⟨?_, StopRefinement.reference_jumpdest m hrun hpc hop pc' hnext, ?_⟩
    · simp [EvmSpec.step, hbyte, EvmSpec.wordOpAvailable, EvmSpec.State.charge,
        EvmSpec.State.next, Nat.not_lt.mpr hgas, pure, Except.pure, Bind.bind, Except.bind]
    · exact ⟨by change s.pc + 1 = pc'.val; rw [hval, h.1], h.2⟩
  have heq := UScalar.add_equiv m.pc 1#usize
  cases hm : (m.pc + 1#usize : RustM Usize).match with
  | ok pc' =>
    rw [hm] at heq
    exact ⟨pc', hstep pc' (RustM.match.isOk.mp hm) (by simpa using heq.2.1)⟩
  | vis e k =>
    rw [RustM.match.isVis.mp hm] at hspec
    exact (WP.spec_vis e k |>.mp hspec).elim
  | div =>
    rw [RustM.match.isDiv.mp hm] at hspec
    exact (WP.spec_div.mp hspec).elim

end PicoEvm.Guillotine
