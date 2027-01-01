import EvmRef.Verification.ThumbPopHandler
import EvmRef.Verification.ThumbPushStack
import EvmRef.Verification.ThumbIszeroStack
import EvmRef.Verification.ThumbIszeroMatch
import EvmRef.Verification.ThumbIszeroWord
import EvmRef.Verification.ThumbIszeroHelper
import EvmRef.Verification.ThumbPushStage
import EvmRef.Verification.ThumbF1600Handler
import EvmRef.Verification.ThumbReturn
import EvmRef.Verification.StopRefinement

/-! Thumb `op_iszero` handler projection. `evm_unop` runs `pop1`, calls
`evm_u256_iszerow` on scratch, `push_word`s the result, and `DONE`s. -/

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open PicoEvm.ThumbReturn (Word aligned)

namespace PicoEvm.ThumbIszeroHandler

/-- `op_not` body over byte memory: frame pop, in-place complement, push. -/
noncomputable def iszeroBody (mem : PicoEvm.ThumbByteLoop.Memory) (readable : Word → Bool)
    (frame scratch : Word) : Option PicoEvm.ThumbPop.Outcome := do
  let r ← PicoEvm.ThumbF1600.pop1FromFrame mem readable frame
  if r.status ≠ 0 then pure r else
    let after := PicoEvm.ThumbIszeroHelper.iszeroWord r.mem scratch.toNat scratch.toNat
    PicoEvm.ThumbAddMemory.pushFromFrame after readable frame scratch

/-- Shared `evm_unop` tail over the body outcome. -/
def iszeroDone (outcome : PicoEvm.ThumbPop.Outcome) (readable : Word → Bool)
    (cpu : PicoEvm.ThumbStop.State) (sp succLiteral haltLiteral : Word) :
    Option (PicoEvm.ThumbStop.State × Word) :=
  PicoEvm.ThumbReturn.doneTail { cpu with r0 := outcome.status } sp succLiteral haltLiteral
    (PicoEvm.ThumbMemory.wordView outcome.mem readable)

theorem iszeroDone_success (outcome : PicoEvm.ThumbPop.Outcome) (readable : Word → Bool)
    (cpu : PicoEvm.ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (savedLR slot target : Word) (hz : outcome.status = 0) (ha : aligned sp)
    (hs : PicoEvm.ThumbMemory.wordView outcome.mem readable (sp + 4) = some savedLR)
    (hlit : PicoEvm.ThumbMemory.wordView outcome.mem readable succLiteral = some slot)
    (hslot : aligned slot)
    (ht : PicoEvm.ThumbMemory.wordView outcome.mem readable slot = some target)
    (htag : target.getLsbD 0 = true) :
    iszeroDone outcome readable cpu sp succLiteral haltLiteral = some
      ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := target
        r1 := savedLR
        n := false
        z := true
        c := true
        v := false}, sp + 8) := by
  exact PicoEvm.ThumbReturn.doneTail_success { cpu with r0 := outcome.status } sp succLiteral
    haltLiteral (PicoEvm.ThumbMemory.wordView outcome.mem readable) savedLR slot target hz ha hs
    hlit hslot ht htag

theorem iszeroDone_error (outcome : PicoEvm.ThumbPop.Outcome) (readable : Word → Bool)
    (cpu : PicoEvm.ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (savedLR target : Word) (hn : outcome.status ≠ 0) (ha : aligned sp)
    (hs : PicoEvm.ThumbMemory.wordView outcome.mem readable (sp + 4) = some savedLR)
    (hlit : PicoEvm.ThumbMemory.wordView outcome.mem readable haltLiteral = some target)
    (htag : target.getLsbD 0 = true) :
    iszeroDone outcome readable cpu sp succLiteral haltLiteral = some
      ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := outcome.status
        r1 := target
        n := outcome.status.msb
        z := false
        c := true
        v := false}, sp + 8) := by
  exact PicoEvm.ThumbReturn.doneTail_error { cpu with r0 := outcome.status } sp succLiteral
    haltLiteral (PicoEvm.ThumbMemory.wordView outcome.mem readable) savedLR target hn ha hs hlit htag

end PicoEvm.ThumbIszeroHandler

namespace PicoEvm.ThumbIszeroHandler

/-- Successful NOT handler: the body agrees with the extracted step and `DONE`
reaches the tagged continuation. Premises: the pop layout, the frame-word reads
after the pop, disjointness of the frame words and the slot from scratch, and
the exit reads after the push. -/
theorem iszero_success_to_continuation (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 21#u8)
    (mem : PicoEvm.ThumbByteLoop.Memory) (readable : Word → Bool)
    (frame scratch baseWord height cap : Word)
    (pre : List PicoEvm.ThumbPop.StackWord) (top : PicoEvm.ThumbPop.StackWord)
    (cpu : PicoEvm.ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (savedLR slot target : Word)
    (hs : m.stack.val = pre ++ [top])
    (hh : height.toNat = pre.length + 1)
    (hcap : height < cap)
    (hfit : baseWord.toNat + 32 * height.toNat < 2^32)
    (hmatch : PicoEvm.ThumbPush.StackMatch mem baseWord.toNat m.stack.val)
    (hsFrame : PicoEvm.ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (hhFrame : PicoEvm.ThumbMemory.wordView mem readable (frame + 36) = some height)
    (hbFrame : height ≠ 0 → PicoEvm.ThumbMemory.wordView mem readable (frame + 28) = some baseWord)
    (haHeight : aligned (frame + 36)) (hrHeight : readable (frame + 36) = true)
    (hlayout : PicoEvm.ThumbF1600.PopLayout baseWord.toNat height (frame + 36).toNat
      scratch.toNat 0 0)
    (hhA : PicoEvm.ThumbMemory.wordView
      (PicoEvm.ThumbIszeroHelper.iszeroWord
        (PicoEvm.ThumbPop.popWordStore mem baseWord height (frame + 36).toNat scratch.toNat).mem
        scratch.toNat scratch.toNat) readable (frame + 36) = some (height - 1))
    (hcA : PicoEvm.ThumbMemory.wordView
      (PicoEvm.ThumbIszeroHelper.iszeroWord
        (PicoEvm.ThumbPop.popWordStore mem baseWord height (frame + 36).toNat scratch.toNat).mem
        scratch.toNat scratch.toNat) readable (frame + 32) = some cap)
    (hbA : PicoEvm.ThumbMemory.wordView
      (PicoEvm.ThumbIszeroHelper.iszeroWord
        (PicoEvm.ThumbPop.popWordStore mem baseWord height (frame + 36).toNat scratch.toNat).mem
        scratch.toNat scratch.toNat) readable (frame + 28) = some baseWord)
    (hslotSep : (PicoEvm.ThumbPush.slotAddress baseWord (height - 1)).toNat + 32 ≤ scratch.toNat ∨
      scratch.toNat + 32 ≤ (PicoEvm.ThumbPush.slotAddress baseWord (height - 1)).toNat)
    (hslotFrame : (PicoEvm.ThumbPush.slotAddress baseWord (height - 1)).toNat + 32 ≤
        (frame + 36).toNat ∨
      (frame + 36).toNat + 4 ≤ (PicoEvm.ThumbPush.slotAddress baseWord (height - 1)).toNat)
    (hframeLive : (frame + 36).toNat + 4 ≤ baseWord.toNat ∨
      baseWord.toNat + 32 * pre.length ≤ (frame + 36).toNat)
    (ha : aligned sp)
    (hreadSp : ∀ b : PicoEvm.ThumbPop.Outcome, b.status = 0 →
      PicoEvm.ThumbMemory.wordView b.mem readable (sp + 4) = some savedLR)
    (hreadLit : ∀ b : PicoEvm.ThumbPop.Outcome, b.status = 0 →
      PicoEvm.ThumbMemory.wordView b.mem readable succLiteral = some slot)
    (hslot : aligned slot)
    (hreadSlot : ∀ b : PicoEvm.ThumbPop.Outcome, b.status = 0 →
      PicoEvm.ThumbMemory.wordView b.mem readable slot = some target)
    (htag : target.getLsbD 0 = true) :
    ∃ (m' : evm_ref.Machine) (outcome : PicoEvm.ThumbPop.Outcome)
      (exit : PicoEvm.ThumbStop.State × Word),
      evm_ref.step m = ok (.Running, m') ∧ m'.pc.val = m.pc.val + 1 ∧
      iszeroBody mem readable frame scratch = some outcome ∧
      outcome.status = 0 ∧ outcome.height.toNat = m'.stack.val.length ∧
      PicoEvm.ThumbPush.StackMatch outcome.mem baseWord.toNat m'.stack.val ∧
      iszeroDone outcome readable cpu sp succLiteral haltLiteral = some exit ∧
      exit = ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := target
        r1 := savedLR
        n := false
        z := true
        c := true
        v := false}, sp + 8) := by
  obtain ⟨p, stk, w, hpv, hstk, hdecode, hstep⟩ :=
    PicoEvm.StopRefinement.reference_iszero_exact m hrun hpc hop pre top hs
  have hne : height ≠ 0 := by
    intro hz
    rw [hz] at hh
    change 0 = pre.length + 1 at hh
    omega
  have hpop1 : PicoEvm.ThumbF1600.pop1FromFrame mem readable frame = some
      (PicoEvm.ThumbPop.popWordStore mem baseWord height (frame + 36).toNat scratch.toNat) :=
    PicoEvm.ThumbF1600.pop1FromFrame_eq mem readable frame scratch baseWord height
      hsFrame hhFrame hbFrame haHeight hrHeight
  have hmatch' : PicoEvm.ThumbPush.StackMatch mem baseWord.toNat (pre ++ [top]) := by
    rw [← hs]; exact hmatch
  let popped : PicoEvm.ThumbPop.Outcome :=
    PicoEvm.ThumbPop.popWordStore mem baseWord height (frame + 36).toNat scratch.toNat
  obtain ⟨hst, hh', hstack, htop, hmem⟩ := PicoEvm.ThumbF1600.popWordStore_success mem baseWord height
    (frame + 36).toNat scratch.toNat 0 0 pre top hh hfit hlayout hmatch'
  have hst0 : popped.status = 0 := hst
  have hscratchDisj : PicoEvm.ThumbF1600.Disjoint scratch.toNat 32 baseWord.toNat
      (32 * pre.length) := by
    have hd := hlayout.scratch_stack
    unfold PicoEvm.ThumbF1600.Disjoint at hd ⊢
    have hlen : height.toNat = pre.length + 1 := hh
    omega
  have hnot := PicoEvm.ThumbIszeroStack.stack_preserved popped.mem scratch baseWord.toNat pre
    hscratchDisj hstack
  have hword : PicoEvm.ThumbPop.WordMatch
      (PicoEvm.ThumbIszeroHelper.iszeroWord popped.mem scratch.toNat scratch.toNat) scratch.toNat
      (PicoEvm.ThumbIszeroWord.iszeroWordWord top) :=
    PicoEvm.ThumbIszeroMatch.wordMatch_iszero popped.mem scratch top htop
  have hsub : (height - 1).toNat = pre.length := by
    rw [BitVec.toNat_sub_of_le (by change 1 ≤ height.toNat; omega)]
    change height.toNat - 1 = pre.length
    omega
  have hroomAfter : ¬ cap ≤ height - 1 := by
    change ¬ (cap.toNat ≤ (height - 1).toNat)
    rw [hsub]
    change height.toNat < cap.toNat at hcap
    omega
  have hfitAfter : baseWord.toNat + 32 * (pre.length + 1) < 2^32 := by
    simpa [hh] using hfit
  have hpush := PicoEvm.ThumbPushStack.pushFromFrame_stack
    (PicoEvm.ThumbIszeroHelper.iszeroWord popped.mem scratch.toNat scratch.toNat) readable frame scratch
    (height - 1) cap baseWord pre (PicoEvm.ThumbIszeroWord.iszeroWordWord top)
    hhA hcA hbA hroomAfter hsub hfitAfter hslotSep hslotFrame hframeLive hnot hword
  obtain ⟨b, hbdef, hbstack⟩ := hpush
  have hbody : iszeroBody mem readable frame scratch = some b := by
    unfold iszeroBody
    rw [hpop1]
    simp only [Bind.bind, Option.bind, Pure.pure]
    rw [if_neg (show ¬ (popped.status ≠ 0) by simp [hst0])]
    simpa [popped, PicoEvm.ThumbAddMemory.pushFromFrame] using hbdef
  have hbdef' : b = PicoEvm.ThumbAddMemory.saveHeight
      ⟨0, (height - 1) + 1, PicoEvm.ThumbByteLoop.copy
        (PicoEvm.ThumbIszeroHelper.iszeroWord popped.mem scratch.toNat scratch.toNat)
        (PicoEvm.ThumbPush.slotAddress baseWord (height - 1)).toNat scratch.toNat 32⟩
      (frame + 36).toNat := by
    have he1 := PicoEvm.ThumbAddMemory.pushFromFrame_eq
      (PicoEvm.ThumbIszeroHelper.iszeroWord popped.mem scratch.toNat scratch.toNat) readable frame scratch
      baseWord (height - 1) cap hhA hcA (fun _ => hbA) (by
        dsimp only
        exact hslotFrame.elim (fun h => Or.inr h) (fun h => Or.inl h))
    rw [he1, ite_eq_right hroomAfter] at hbdef
    exact (Option.some.inj hbdef).symm
  have hbstatus : b.status = 0 := by rw [hbdef']; rfl
  have hbheight : b.height.toNat = pre.length + 1 := by
    rw [hbdef']
    simp only [PicoEvm.ThumbAddMemory.saveHeight]
    rw [BitVec.sub_add_cancel, hh]
  have hbytes : AddReference.bytes w = AddReference.bytes (PicoEvm.ThumbIszeroWord.iszeroWordWord top) :=
    PicoEvm.ThumbIszeroWord.bytes_iszero_eq hdecode
  have hwval : w.val = (PicoEvm.ThumbIszeroWord.iszeroWordWord top).val := by
    apply List.ext_getElem
    · have hlen := congrArg List.length hbytes
      simpa [PicoEvm.AddReference.bytes] using hlen
    · intro i h1 h2
      have hb := congrArg (fun l => l[i]?) hbytes
      simp only [PicoEvm.AddReference.bytes, List.getElem?_map] at hb
      have hlt1 : i < w.val.length := h1
      have hlt2 : i < (PicoEvm.ThumbIszeroWord.iszeroWordWord top).val.length := h2
      rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hb
      have hbv : (w.val[i]'hlt1).bv = ((PicoEvm.ThumbIszeroWord.iszeroWordWord top).val[i]'hlt2).bv :=
        Option.some.inj hb
      exact Aeneas.Std.U8.bv_eq_imp_eq _ _ hbv
  have hweq : w = PicoEvm.ThumbIszeroWord.iszeroWordWord top :=
    Aeneas.Std.Array.ext _ _ hwval
  have hstackEq : ({m with pc := p, stack := stk} : evm_ref.Machine).stack.val =
      pre ++ [PicoEvm.ThumbIszeroWord.iszeroWordWord top] := by
    rw [hstk, hweq]
  have hpEq : ({m with pc := p, stack := stk} : evm_ref.Machine).pc.val = m.pc.val + 1 := hpv
  have hbstack' : PicoEvm.ThumbPush.StackMatch b.mem baseWord.toNat
      ({m with pc := p, stack := stk} : evm_ref.Machine).stack.val := by
    rw [hstackEq]; exact hbstack
  have hbheight' : b.height.toNat =
      ({m with pc := p, stack := stk} : evm_ref.Machine).stack.val.length := by
    rw [hstackEq, hbheight]
    simp
  let exit : PicoEvm.ThumbStop.State × Word :=
    ({ cpu with
      pc := target &&& 0xfffffffe
      r0 := target
      r1 := savedLR
      n := false
      z := true
      c := true
      v := false}, sp + 8)
  have hexit : iszeroDone b readable cpu sp succLiteral haltLiteral = some exit :=
    iszeroDone_success b readable cpu sp succLiteral haltLiteral savedLR slot target
      hbstatus ha (hreadSp b hbstatus) (hreadLit b hbstatus) hslot (hreadSlot b hbstatus) htag
  exact ⟨{m with pc := p, stack := stk}, b, exit, hstep, hpEq, hbody, hbstatus,
    hbheight', hbstack', hexit, rfl⟩

end PicoEvm.ThumbIszeroHandler

namespace PicoEvm.ThumbIszeroHandler

/-- Empty-stack NOT halts with status 3 through the interpreter epilogue. -/
theorem iszero_underflow_to_halt (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 21#u8)
    (hs : m.stack.val = [])
    (mem : PicoEvm.ThumbByteLoop.Memory) (readable : Word → Bool) (frame scratch : Word)
    (cpu : PicoEvm.ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (savedLR target : Word)
    (hsFrame : PicoEvm.ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (hhFrame : PicoEvm.ThumbMemory.wordView mem readable (frame + 36) = some 0)
    (ha : aligned sp)
    (hreadSp : PicoEvm.ThumbMemory.wordView mem readable (sp + 4) = some savedLR)
    (hlit : PicoEvm.ThumbMemory.wordView mem readable haltLiteral = some target)
    (htag : target.getLsbD 0 = true) :
    ∃ exit, evm_ref.step m = ok (.Underflow, {m with status := .Underflow}) ∧
      iszeroBody mem readable frame scratch = some ⟨3, 0, mem⟩ ∧
      iszeroDone ⟨3, 0, mem⟩ readable cpu sp succLiteral haltLiteral = some exit ∧
      exit = ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := 3
        r1 := target
        n := (3 : Word).msb
        z := false
        c := true
        v := false}, sp + 8) := by
  have href := PicoEvm.StopRefinement.reference_iszero_underflow m hrun hpc hop hs
  have hbody : iszeroBody mem readable frame scratch = some ⟨3, 0, mem⟩ := by
    unfold iszeroBody
    rw [PicoEvm.ThumbF1600.pop1FromFrame_empty mem readable frame scratch hsFrame hhFrame]
    simp
  have hn : (3 : Word) ≠ 0 := by decide
  have hs' : PicoEvm.ThumbMemory.wordView mem readable (sp + 4) = some savedLR := hreadSp
  have hexit : iszeroDone ⟨3, 0, mem⟩ readable cpu sp succLiteral haltLiteral = some
      ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := 3
        r1 := target
        n := (3 : Word).msb
        z := false
        c := true
        v := false}, sp + 8) :=
    iszeroDone_error ⟨3, 0, mem⟩ readable cpu sp succLiteral haltLiteral savedLR target hn ha hs'
      hlit htag
  exact ⟨_, href, hbody, hexit, rfl⟩

end PicoEvm.ThumbIszeroHandler
