import EvmRef.Verification.ThumbF1600Handler
import EvmRef.Verification.ThumbReturn
import EvmRef.Verification.StopRefinement

/-! Thumb `op_pop` handler projection. The handler is `pop1` followed by
`DONE`; no host callback, no memory expansion. -/

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open PicoEvm.ThumbReturn (Word aligned)

namespace PicoEvm.ThumbPopHandler

abbrev Memory := ThumbByteLoop.Memory

/-- The handler body is the frame-backed single pop. -/
def popBody (mem : Memory) (readable : Word → Bool) (frame : Word) :
    Option ThumbPop.Outcome :=
  PicoEvm.ThumbF1600.pop1FromFrame mem readable frame

/-- `DONE` over the body outcome. -/
def popDone (outcome : ThumbPop.Outcome) (readable : Word → Bool)
    (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word) :
    Option (ThumbStop.State × Word) :=
  ThumbReturn.doneTail { cpu with r0 := outcome.status } sp succLiteral haltLiteral
    (ThumbMemory.wordView outcome.mem readable)

theorem popDone_success (outcome : ThumbPop.Outcome) (readable : Word → Bool)
    (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (savedLR slot target : Word) (hz : outcome.status = 0) (ha : aligned sp)
    (hs : ThumbMemory.wordView outcome.mem readable (sp + 4) = some savedLR)
    (hlit : ThumbMemory.wordView outcome.mem readable succLiteral = some slot)
    (hslot : aligned slot)
    (ht : ThumbMemory.wordView outcome.mem readable slot = some target)
    (htag : target.getLsbD 0 = true) :
    popDone outcome readable cpu sp succLiteral haltLiteral = some
      ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := target
        r1 := savedLR
        n := false
        z := true
        c := true
        v := false}, sp + 8) := by
  exact ThumbReturn.doneTail_success { cpu with r0 := outcome.status } sp succLiteral
    haltLiteral (ThumbMemory.wordView outcome.mem readable) savedLR slot target hz ha hs
    hlit hslot ht htag

theorem popDone_error (outcome : ThumbPop.Outcome) (readable : Word → Bool)
    (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (savedLR target : Word) (hn : outcome.status ≠ 0) (ha : aligned sp)
    (hs : ThumbMemory.wordView outcome.mem readable (sp + 4) = some savedLR)
    (hlit : ThumbMemory.wordView outcome.mem readable haltLiteral = some target)
    (htag : target.getLsbD 0 = true) :
    popDone outcome readable cpu sp succLiteral haltLiteral = some
      ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := outcome.status
        r1 := target
        n := outcome.status.msb
        z := false
        c := true
        v := false}, sp + 8) := by
  exact ThumbReturn.doneTail_error { cpu with r0 := outcome.status } sp succLiteral
    haltLiteral (ThumbMemory.wordView outcome.mem readable) savedLR target hn ha hs hlit htag

/-- Empty-stack POP halts with status 3 through the interpreter epilogue. -/
theorem pop_underflow_to_halt (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 80#u8)
    (hs : m.stack.val = [])
    (mem : Memory) (readable : Word → Bool) (frame scratch : Word)
    (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (savedLR target : Word)
    (hsFrame : ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (hhFrame : ThumbMemory.wordView mem readable (frame + 36) = some 0)
    (ha : aligned sp)
    (hreadSp : ThumbMemory.wordView mem readable (sp + 4) = some savedLR)
    (hlit : ThumbMemory.wordView mem readable haltLiteral = some target)
    (htag : target.getLsbD 0 = true) :
    ∃ exit, evm_ref.step m = ok (.Underflow, {m with status := .Underflow}) ∧
      popBody mem readable frame = some ⟨3, 0, mem⟩ ∧
      popDone ⟨3, 0, mem⟩ readable cpu sp succLiteral haltLiteral = some exit ∧
      exit = ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := 3
        r1 := target
        n := (3 : Word).msb
        z := false
        c := true
        v := false}, sp + 8) := by
  have href := PicoEvm.StopRefinement.reference_pop_underflow m hrun hpc hop hs
  have hbody : popBody mem readable frame = some ⟨3, 0, mem⟩ := by
    unfold popBody
    exact PicoEvm.ThumbF1600.pop1FromFrame_empty mem readable frame scratch hsFrame hhFrame
  have hn : (3 : Word) ≠ 0 := by decide
  have hs' : ThumbMemory.wordView mem readable (sp + 4) = some savedLR := hreadSp
  have hexit : popDone ⟨3, 0, mem⟩ readable cpu sp succLiteral haltLiteral = some
      ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := 3
        r1 := target
        n := (3 : Word).msb
        z := false
        c := true
        v := false}, sp + 8) :=
    popDone_error ⟨3, 0, mem⟩ readable cpu sp succLiteral haltLiteral savedLR target hn ha hs'
      hlit htag
  exact ⟨_, href, hbody, hexit, rfl⟩

/-- Successful POP handler: the body agrees with the extracted step and `DONE`
reaches the tagged continuation. -/
theorem pop_success_to_continuation (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 80#u8)
    (mem : Memory) (readable : Word → Bool) (frame scratch baseWord height : Word)
    (pre : List ThumbPop.StackWord) (top : ThumbPop.StackWord)
    (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (_fn savedLR slot target : Word)
    (hs : m.stack.val = pre ++ [top])
    (hh : height.toNat = pre.length + 1)
    (hfit : baseWord.toNat + 32 * height.toNat < 2^32)
    (hmatch : ThumbPush.StackMatch mem baseWord.toNat m.stack.val)
    (hsFrame : ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (hhFrame : ThumbMemory.wordView mem readable (frame + 36) = some height)
    (hbFrame : height ≠ 0 → ThumbMemory.wordView mem readable (frame + 28) = some baseWord)
    (haHeight : aligned (frame + 36)) (hrHeight : readable (frame + 36) = true)
    (hlayout : PicoEvm.ThumbF1600.PopLayout baseWord.toNat height (frame + 36).toNat
      scratch.toNat 0 0)
    (_hscratchFrame : PicoEvm.ThumbF1600.Disjoint scratch.toNat 32 (frame + 48).toNat 4)
    (_hheightFrame : PicoEvm.ThumbF1600.Disjoint (frame + 36).toNat 4 (frame + 48).toNat 4)
    (ha : aligned sp)
    (hreadSp : ThumbMemory.wordView mem readable (sp + 4) = some savedLR)
    (hreadLit : ThumbMemory.wordView mem readable succLiteral = some slot)
    (hslot : aligned slot)
    (hreadSlot : ThumbMemory.wordView mem readable slot = some target)
    (htag : target.getLsbD 0 = true)
    (hsurv : ∀ a ∈ ([sp + 4, succLiteral, slot] : List Word),
      PicoEvm.ThumbF1600Handler.ReadSurvives a.toNat
        [(scratch.toNat, 32), ((frame + 36).toNat, 4)]) :
    ∃ m' exit, evm_ref.step m = ok (.Running, m') ∧ m'.pc.val = m.pc.val + 1 ∧
      m'.stack.val = pre ∧
      popDone (⟨0, height - 1, (ThumbPop.popWordStore mem baseWord height
        (frame + 36).toNat scratch.toNat).mem⟩ : ThumbPop.Outcome) readable cpu sp
        succLiteral haltLiteral = some exit ∧
      exit = ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := target
        r1 := savedLR
        n := false
        z := true
        c := true
        v := false}, sp + 8) := by
  obtain ⟨p, stk, hpv, hstk, hstep⟩ := PicoEvm.StopRefinement.reference_pop_exact m hrun hpc hop
    pre top hs
  have hne : height ≠ 0 := by
    intro hz
    rw [hz] at hh
    change 0 = pre.length + 1 at hh
    omega
  have hpop1 : PicoEvm.ThumbF1600.pop1FromFrame mem readable frame = some
      (ThumbPop.popWordStore mem baseWord height (frame + 36).toNat scratch.toNat) :=
    PicoEvm.ThumbF1600.pop1FromFrame_eq mem readable frame scratch baseWord height
      hsFrame hhFrame hbFrame haHeight hrHeight
  have hmatch' : ThumbPush.StackMatch mem baseWord.toNat (pre ++ [top]) := by
    rw [← hs]
    exact hmatch
  obtain ⟨hst, hh', hstack, htop, hmem⟩ := PicoEvm.ThumbF1600.popWordStore_success mem baseWord height
    (frame + 36).toNat scratch.toNat 0 0 pre top hh hfit hlayout hmatch'
  let outcome : ThumbPop.Outcome :=
    ⟨0, height - 1, (ThumbPop.popWordStore mem baseWord height (frame + 36).toNat scratch.toNat).mem⟩
  have hdef : (ThumbPop.popWordStore mem baseWord height (frame + 36).toNat scratch.toNat) =
      ThumbPop.popWordStore mem baseWord height (frame + 36).toNat scratch.toNat := rfl
  have hstage : PicoEvm.ThumbF1600Handler.StagePreserves mem outcome.mem
      [(scratch.toNat, 32), ((frame + 36).toNat, 4)] :=
    PicoEvm.ThumbF1600Handler.popStage mem baseWord height (frame + 36).toNat scratch.toNat
      (ThumbPop.popWordStore mem baseWord height (frame + 36).toNat scratch.toNat) hdef hne
  have hexitSp : ThumbMemory.wordView outcome.mem readable (sp + 4) =
      ThumbMemory.wordView mem readable (sp + 4) :=
    PicoEvm.ThumbF1600Handler.wordView_survives mem outcome.mem readable (sp + 4)
      [(scratch.toNat, 32), ((frame + 36).toNat, 4)] hstage
      (hsurv (sp + 4) (by simp))
  have hexitLit : ThumbMemory.wordView outcome.mem readable succLiteral =
      ThumbMemory.wordView mem readable succLiteral :=
    PicoEvm.ThumbF1600Handler.wordView_survives mem outcome.mem readable succLiteral
      [(scratch.toNat, 32), ((frame + 36).toNat, 4)] hstage
      (hsurv succLiteral (by simp))
  have hexitSlot : ThumbMemory.wordView outcome.mem readable slot =
      ThumbMemory.wordView mem readable slot :=
    PicoEvm.ThumbF1600Handler.wordView_survives mem outcome.mem readable slot
      [(scratch.toNat, 32), ((frame + 36).toNat, 4)] hstage
      (hsurv slot (by simp))
  have hs' : ThumbMemory.wordView outcome.mem readable (sp + 4) = some savedLR := by
    rw [hexitSp]; exact hreadSp
  have hlit' : ThumbMemory.wordView outcome.mem readable succLiteral = some slot := by
    rw [hexitLit]; exact hreadLit
  have ht' : ThumbMemory.wordView outcome.mem readable slot = some target := by
    rw [hexitSlot]; exact hreadSlot
  have hz : outcome.status = 0 := rfl
  let exit : ThumbStop.State × Word :=
    ({ cpu with
      pc := target &&& 0xfffffffe
      r0 := target
      r1 := savedLR
      n := false
      z := true
      c := true
      v := false}, sp + 8)
  have hexit : popDone outcome readable cpu sp succLiteral haltLiteral = some exit :=
    popDone_success outcome readable cpu sp succLiteral haltLiteral savedLR slot target hz
      ha hs' hlit' hslot ht' htag
  exact ⟨{m with pc := p, stack := stk}, exit, hstep, hpv, hstk, hexit, rfl⟩

end PicoEvm.ThumbPopHandler
