import EvmRef.Verification.ThumbLogicSuccess
import EvmRef.Verification.ThumbLogicBody
import EvmRef.Verification.StopRefinement

/-!
# End-to-end Thumb binary logic handler success (AND/OR/XOR)

Composes `ThumbLogicSuccess.ordered_success` with the `DONE` tail
(`ThumbLogicBody.logicDone`) and the extracted reference steps
`reference_{and,or,xor}_exact`.
-/

namespace PicoEvm.ThumbLogicHandler

open Aeneas CoreModels
open PicoEvm.ThumbByteLoop (Memory)
open PicoEvm.ThumbReturn (Word aligned)
open Aeneas.Std RustM

/-- Generic binary-logic handler success: given the reference step (with the
decoded result word), the ordered body agrees and the `DONE` tail reaches the
tagged continuation. -/
theorem success_to_continuation (op : BitVec 8 → BitVec 8 → BitVec 8)
    (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length)
    (mem : Memory) (readable : Word → Bool) (frame base height cap scratch : Word)
    (pre : List PicoEvm.ThumbPop.StackWord) (second top : PicoEvm.ThumbPop.StackWord)
    (cpu : PicoEvm.ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (savedLR slot target : Word)
    (hstack : m.stack.val = (pre ++ [second]) ++ [top]) (hlen : height.toNat = pre.length + 2)
    (hcap : height ≤ cap) (hfit : base.toNat + 32 * height.toNat < 2^32)
    (hsep : scratch.toNat + 64 ≤ base.toNat ∨ base.toNat + 32 * height.toNat ≤ scratch.toNat)
    (hmatch : PicoEvm.ThumbPush.StackMatch mem base.toNat m.stack.val)
    (hh : PicoEvm.ThumbMemory.wordView mem readable (frame + 36) = some height)
    (hb : PicoEvm.ThumbMemory.wordView mem readable (frame + 28) = some base)
    (hc : PicoEvm.ThumbMemory.wordView mem readable (frame + 32) = some cap)
    (hs : PicoEvm.ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (halign : aligned (frame + 36)) (hread : readable (frame + 36) = true)
    (hsfit : scratch.toNat + 64 ≤ 2^32)
    (hscratch : ∀ a ∈ [frame + 28, frame + 32, frame + 36, frame + 48],
      a.toNat + 4 ≤ scratch.toNat ∨ scratch.toNat + 64 ≤ a.toNat)
    (hother : ∀ a ∈ [frame + 28, frame + 32, frame + 48],
      a.toNat + 4 ≤ (frame + 36).toNat ∨ (frame + 36).toNat + 4 ≤ a.toNat)
    (hframe : (frame + 36).toNat + 4 ≤ base.toNat ∨
      base.toNat + 32 * height.toNat ≤ (frame + 36).toNat)
    (hasp : aligned sp)
    (hlr : ∀ b : PicoEvm.ThumbPop.Outcome, b.status = 0 →
      PicoEvm.ThumbMemory.wordView b.mem readable (sp + 4) = some savedLR)
    (hlit : ∀ b : PicoEvm.ThumbPop.Outcome, b.status = 0 →
      PicoEvm.ThumbMemory.wordView b.mem readable succLiteral = some slot)
    (hslot : aligned slot)
    (hslotRead : ∀ b : PicoEvm.ThumbPop.Outcome, b.status = 0 →
      PicoEvm.ThumbMemory.wordView b.mem readable slot = some target)
    (htag : target.getLsbD 0 = true)
    (href : ∃ (p : Usize) (stk : CoreModels.alloc.vec.Vec PicoEvm.AddReference.WordBytes)
        (w : PicoEvm.ThumbPop.StackWord),
      p.val = m.pc.val + 1 ∧ stk.val = pre ++ [w] ∧
      PicoEvm.AddReference.decode w =
        PicoEvm.AddReference.decode (PicoEvm.ThumbLogicMatch.logicWordWord op top second) ∧
      evm_ref.step m = ok (.Running, {m with pc := p, stack := stk})) :
    ∃ (m' : evm_ref.Machine) (r : PicoEvm.ThumbPop.Outcome)
      (exit : PicoEvm.ThumbStop.State × Word),
      evm_ref.step m = ok (.Running, m') ∧ m'.pc.val = m.pc.val + 1 ∧
      r.status = 0 ∧ r.height.toNat = m'.stack.val.length ∧
      PicoEvm.ThumbPush.StackMatch r.mem base.toNat m'.stack.val ∧
      PicoEvm.ThumbLogicMemory.stackBodyFromFrame op mem readable frame = some r ∧
      PicoEvm.ThumbLogicBody.logicDone r readable cpu sp succLiteral haltLiteral = some exit ∧
      exit = ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := target
        r1 := savedLR
        n := false
        z := true
        c := true
        v := false}, sp + 8) := by
  obtain ⟨p, stk, w, hpv, hstk, hdec, hstep⟩ := href
  have hs2 : (scratch + 32).toNat = scratch.toNat + 32 := by
    have h32 : (32 : Word).toNat = 32 := by decide
    rw [BitVec.toNat_add, h32]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨m', r, hbody, hstep', hnext, hstatus, hheight, hview, hmatch'⟩ :=
    PicoEvm.ThumbLogicSuccess.ordered_success op m hrun hpc mem readable frame base height cap
      scratch pre second top w p stk hstack hlen hcap hfit hsep hmatch hs2 hh hb hc hs halign
      hread hsfit hscratch hother hframe hstep hpv hstk hdec
  refine ⟨m', r, ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := target
        r1 := savedLR
        n := false
        z := true
        c := true
        v := false}, sp + 8), hstep', hnext, hstatus, hheight, hmatch', hbody, ?_, rfl⟩
  exact PicoEvm.ThumbLogicBody.logicDone_success r readable cpu sp succLiteral haltLiteral
    savedLR slot target hstatus hasp (hlr r hstatus) (hlit r hstatus) hslot
    (hslotRead r hstatus) htag

/-- `op_and` (0x16) success path. -/
theorem and_success_to_continuation (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 22#u8)
    (mem : Memory) (readable : Word → Bool) (frame base height cap scratch : Word)
    (pre : List PicoEvm.ThumbPop.StackWord) (second top : PicoEvm.ThumbPop.StackWord)
    (cpu : PicoEvm.ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (savedLR slot target : Word)
    (hstack : m.stack.val = (pre ++ [second]) ++ [top]) (hlen : height.toNat = pre.length + 2)
    (hcap : height ≤ cap) (hfit : base.toNat + 32 * height.toNat < 2^32)
    (hsep : scratch.toNat + 64 ≤ base.toNat ∨ base.toNat + 32 * height.toNat ≤ scratch.toNat)
    (hmatch : PicoEvm.ThumbPush.StackMatch mem base.toNat m.stack.val)
    (hh : PicoEvm.ThumbMemory.wordView mem readable (frame + 36) = some height)
    (hb : PicoEvm.ThumbMemory.wordView mem readable (frame + 28) = some base)
    (hc : PicoEvm.ThumbMemory.wordView mem readable (frame + 32) = some cap)
    (hs : PicoEvm.ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (halign : aligned (frame + 36)) (hread : readable (frame + 36) = true)
    (hsfit : scratch.toNat + 64 ≤ 2^32)
    (hscratch : ∀ a ∈ [frame + 28, frame + 32, frame + 36, frame + 48],
      a.toNat + 4 ≤ scratch.toNat ∨ scratch.toNat + 64 ≤ a.toNat)
    (hother : ∀ a ∈ [frame + 28, frame + 32, frame + 48],
      a.toNat + 4 ≤ (frame + 36).toNat ∨ (frame + 36).toNat + 4 ≤ a.toNat)
    (hframe : (frame + 36).toNat + 4 ≤ base.toNat ∨
      base.toNat + 32 * height.toNat ≤ (frame + 36).toNat)
    (hasp : aligned sp)
    (hlr : ∀ b : PicoEvm.ThumbPop.Outcome, b.status = 0 →
      PicoEvm.ThumbMemory.wordView b.mem readable (sp + 4) = some savedLR)
    (hlit : ∀ b : PicoEvm.ThumbPop.Outcome, b.status = 0 →
      PicoEvm.ThumbMemory.wordView b.mem readable succLiteral = some slot)
    (hslot : aligned slot)
    (hslotRead : ∀ b : PicoEvm.ThumbPop.Outcome, b.status = 0 →
      PicoEvm.ThumbMemory.wordView b.mem readable slot = some target)
    (htag : target.getLsbD 0 = true) :
    ∃ (m' : evm_ref.Machine) (r : PicoEvm.ThumbPop.Outcome)
      (exit : PicoEvm.ThumbStop.State × Word),
      evm_ref.step m = ok (.Running, m') ∧ m'.pc.val = m.pc.val + 1 ∧
      r.status = 0 ∧ r.height.toNat = m'.stack.val.length ∧
      PicoEvm.ThumbPush.StackMatch r.mem base.toNat m'.stack.val ∧
      PicoEvm.ThumbLogicMemory.stackBodyFromFrame (fun x y => x &&& y) mem readable frame = some r ∧
      PicoEvm.ThumbLogicBody.logicDone r readable cpu sp succLiteral haltLiteral = some exit ∧
      exit = ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := target
        r1 := savedLR
        n := false
        z := true
        c := true
        v := false}, sp + 8) := by
  obtain ⟨p, stk, w, hpv, hstk, hdec, hstep⟩ :=
    PicoEvm.StopRefinement.reference_and_exact m hrun hpc hop pre second top hstack
  refine success_to_continuation (fun x y => x &&& y) m hrun hpc mem readable frame base height
    cap scratch pre second top cpu sp succLiteral haltLiteral savedLR slot target hstack hlen hcap
    hfit hsep hmatch hh hb hc hs halign hread hsfit hscratch hother hframe hasp hlr hlit hslot
    hslotRead htag ?_
  exact ⟨p, stk, w, hpv, hstk,
    hdec.trans (PicoEvm.ThumbLogicMatch.decode_logicWordWord_and top second).symm, hstep⟩

/-- `op_or` (0x17) success path. -/
theorem or_success_to_continuation (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 23#u8)
    (mem : Memory) (readable : Word → Bool) (frame base height cap scratch : Word)
    (pre : List PicoEvm.ThumbPop.StackWord) (second top : PicoEvm.ThumbPop.StackWord)
    (cpu : PicoEvm.ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (savedLR slot target : Word)
    (hstack : m.stack.val = (pre ++ [second]) ++ [top]) (hlen : height.toNat = pre.length + 2)
    (hcap : height ≤ cap) (hfit : base.toNat + 32 * height.toNat < 2^32)
    (hsep : scratch.toNat + 64 ≤ base.toNat ∨ base.toNat + 32 * height.toNat ≤ scratch.toNat)
    (hmatch : PicoEvm.ThumbPush.StackMatch mem base.toNat m.stack.val)
    (hh : PicoEvm.ThumbMemory.wordView mem readable (frame + 36) = some height)
    (hb : PicoEvm.ThumbMemory.wordView mem readable (frame + 28) = some base)
    (hc : PicoEvm.ThumbMemory.wordView mem readable (frame + 32) = some cap)
    (hs : PicoEvm.ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (halign : aligned (frame + 36)) (hread : readable (frame + 36) = true)
    (hsfit : scratch.toNat + 64 ≤ 2^32)
    (hscratch : ∀ a ∈ [frame + 28, frame + 32, frame + 36, frame + 48],
      a.toNat + 4 ≤ scratch.toNat ∨ scratch.toNat + 64 ≤ a.toNat)
    (hother : ∀ a ∈ [frame + 28, frame + 32, frame + 48],
      a.toNat + 4 ≤ (frame + 36).toNat ∨ (frame + 36).toNat + 4 ≤ a.toNat)
    (hframe : (frame + 36).toNat + 4 ≤ base.toNat ∨
      base.toNat + 32 * height.toNat ≤ (frame + 36).toNat)
    (hasp : aligned sp)
    (hlr : ∀ b : PicoEvm.ThumbPop.Outcome, b.status = 0 →
      PicoEvm.ThumbMemory.wordView b.mem readable (sp + 4) = some savedLR)
    (hlit : ∀ b : PicoEvm.ThumbPop.Outcome, b.status = 0 →
      PicoEvm.ThumbMemory.wordView b.mem readable succLiteral = some slot)
    (hslot : aligned slot)
    (hslotRead : ∀ b : PicoEvm.ThumbPop.Outcome, b.status = 0 →
      PicoEvm.ThumbMemory.wordView b.mem readable slot = some target)
    (htag : target.getLsbD 0 = true) :
    ∃ (m' : evm_ref.Machine) (r : PicoEvm.ThumbPop.Outcome)
      (exit : PicoEvm.ThumbStop.State × Word),
      evm_ref.step m = ok (.Running, m') ∧ m'.pc.val = m.pc.val + 1 ∧
      r.status = 0 ∧ r.height.toNat = m'.stack.val.length ∧
      PicoEvm.ThumbPush.StackMatch r.mem base.toNat m'.stack.val ∧
      PicoEvm.ThumbLogicMemory.stackBodyFromFrame (fun x y => x ||| y) mem readable frame = some r ∧
      PicoEvm.ThumbLogicBody.logicDone r readable cpu sp succLiteral haltLiteral = some exit ∧
      exit = ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := target
        r1 := savedLR
        n := false
        z := true
        c := true
        v := false}, sp + 8) := by
  obtain ⟨p, stk, w, hpv, hstk, hdec, hstep⟩ :=
    PicoEvm.StopRefinement.reference_or_exact m hrun hpc hop pre second top hstack
  refine success_to_continuation (fun x y => x ||| y) m hrun hpc mem readable frame base height
    cap scratch pre second top cpu sp succLiteral haltLiteral savedLR slot target hstack hlen hcap
    hfit hsep hmatch hh hb hc hs halign hread hsfit hscratch hother hframe hasp hlr hlit hslot
    hslotRead htag ?_
  exact ⟨p, stk, w, hpv, hstk,
    hdec.trans (PicoEvm.ThumbLogicMatch.decode_logicWordWord_or top second).symm, hstep⟩

/-- `op_xor` (0x18) success path. -/
theorem xor_success_to_continuation (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 24#u8)
    (mem : Memory) (readable : Word → Bool) (frame base height cap scratch : Word)
    (pre : List PicoEvm.ThumbPop.StackWord) (second top : PicoEvm.ThumbPop.StackWord)
    (cpu : PicoEvm.ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (savedLR slot target : Word)
    (hstack : m.stack.val = (pre ++ [second]) ++ [top]) (hlen : height.toNat = pre.length + 2)
    (hcap : height ≤ cap) (hfit : base.toNat + 32 * height.toNat < 2^32)
    (hsep : scratch.toNat + 64 ≤ base.toNat ∨ base.toNat + 32 * height.toNat ≤ scratch.toNat)
    (hmatch : PicoEvm.ThumbPush.StackMatch mem base.toNat m.stack.val)
    (hh : PicoEvm.ThumbMemory.wordView mem readable (frame + 36) = some height)
    (hb : PicoEvm.ThumbMemory.wordView mem readable (frame + 28) = some base)
    (hc : PicoEvm.ThumbMemory.wordView mem readable (frame + 32) = some cap)
    (hs : PicoEvm.ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (halign : aligned (frame + 36)) (hread : readable (frame + 36) = true)
    (hsfit : scratch.toNat + 64 ≤ 2^32)
    (hscratch : ∀ a ∈ [frame + 28, frame + 32, frame + 36, frame + 48],
      a.toNat + 4 ≤ scratch.toNat ∨ scratch.toNat + 64 ≤ a.toNat)
    (hother : ∀ a ∈ [frame + 28, frame + 32, frame + 48],
      a.toNat + 4 ≤ (frame + 36).toNat ∨ (frame + 36).toNat + 4 ≤ a.toNat)
    (hframe : (frame + 36).toNat + 4 ≤ base.toNat ∨
      base.toNat + 32 * height.toNat ≤ (frame + 36).toNat)
    (hasp : aligned sp)
    (hlr : ∀ b : PicoEvm.ThumbPop.Outcome, b.status = 0 →
      PicoEvm.ThumbMemory.wordView b.mem readable (sp + 4) = some savedLR)
    (hlit : ∀ b : PicoEvm.ThumbPop.Outcome, b.status = 0 →
      PicoEvm.ThumbMemory.wordView b.mem readable succLiteral = some slot)
    (hslot : aligned slot)
    (hslotRead : ∀ b : PicoEvm.ThumbPop.Outcome, b.status = 0 →
      PicoEvm.ThumbMemory.wordView b.mem readable slot = some target)
    (htag : target.getLsbD 0 = true) :
    ∃ (m' : evm_ref.Machine) (r : PicoEvm.ThumbPop.Outcome)
      (exit : PicoEvm.ThumbStop.State × Word),
      evm_ref.step m = ok (.Running, m') ∧ m'.pc.val = m.pc.val + 1 ∧
      r.status = 0 ∧ r.height.toNat = m'.stack.val.length ∧
      PicoEvm.ThumbPush.StackMatch r.mem base.toNat m'.stack.val ∧
      PicoEvm.ThumbLogicMemory.stackBodyFromFrame (fun x y => x ^^^ y) mem readable frame = some r ∧
      PicoEvm.ThumbLogicBody.logicDone r readable cpu sp succLiteral haltLiteral = some exit ∧
      exit = ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := target
        r1 := savedLR
        n := false
        z := true
        c := true
        v := false}, sp + 8) := by
  obtain ⟨p, stk, w, hpv, hstk, hdec, hxw, hstep⟩ :=
    PicoEvm.StopRefinement.reference_xor_exact m hrun hpc hop pre second top hstack
  refine success_to_continuation (fun x y => x ^^^ y) m hrun hpc mem readable frame base height
    cap scratch pre second top cpu sp succLiteral haltLiteral savedLR slot target hstack hlen hcap
    hfit hsep hmatch hh hb hc hs halign hread hsfit hscratch hother hframe hasp hlr hlit hslot
    hslotRead htag ?_
  have hdec' : PicoEvm.AddReference.decode w =
      PicoEvm.AddReference.decode top ^^^ PicoEvm.AddReference.decode second := by
    rw [hdec, BitVec.xor_comm]
  exact ⟨p, stk, w, hpv, hstk,
    hdec'.trans (PicoEvm.ThumbLogicMatch.decode_logicWordWord_xor top second).symm, hstep⟩

end PicoEvm.ThumbLogicHandler
