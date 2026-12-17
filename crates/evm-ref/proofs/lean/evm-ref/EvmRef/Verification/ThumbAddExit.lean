module

public import EvmRef.Verification.ThumbAddMemory

@[expose] public section

namespace PicoEvm.ThumbAddExit

open ThumbReturn (Word aligned)

/-- The post-helper tail of `evm_binop` reads both words of `pop {r0,r1}`.
The saved function word is discarded; the saved LR remains in r1 on success.
Literal addresses have already been resolved. -/
def tail (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word) (mem : ThumbReturn.Memory) :
    Option (ThumbStop.State × Word) := do
  if aligned sp then
    let _ ← mem sp
    let savedLR ← mem (sp + 4)
    let flags := {cpu with n := cpu.r0.msb, z := cpu.r0 == 0, c := true, v := false}
    if cpu.r0 = 0 then
      let slot ← mem succLiteral
      if aligned slot then
        let target ← mem slot
        if target.getLsbD 0 then
          some ({flags with pc := target &&& 0xfffffffe, r0 := target, r1 := savedLR}, sp + 8)
        else none
      else none
    else
      let target ← mem haltLiteral
      if target.getLsbD 0 then
        some ({flags with pc := target &&& 0xfffffffe, r1 := target}, sp + 8)
      else none
  else none

/-- After the extra saved-word read, the two tails have identical projected effects. -/
theorem tail_eq_done (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (mem : ThumbReturn.Memory) (fn : Word) (ha : aligned sp) (hf : mem sp = some fn) :
    tail cpu sp succLiteral haltLiteral mem = ThumbReturn.doneTail cpu sp succLiteral haltLiteral mem := by
  unfold tail ThumbReturn.doneTail
  rw [ite_eq_left ha, ite_eq_left ha]
  simp only [hf, Bind.bind, Option.bind]

/-- Even though the value is discarded, a missing first stack word blocks the tail. -/
theorem tail_missing (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (mem : ThumbReturn.Memory) (hf : mem sp = none) : tail cpu sp succLiteral haltLiteral mem = none := by
  unfold tail
  split
  · rw [hf]
    rfl
  · rfl

theorem tail_untagged_error (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (mem : ThumbReturn.Memory) (fn savedLR target : Word) (hn : cpu.r0 ≠ 0)
    (ha : aligned sp) (hf : mem sp = some fn) (hlr : mem (sp + 4) = some savedLR)
    (ht : mem haltLiteral = some target) (htag : target.getLsbD 0 = false) :
    tail cpu sp succLiteral haltLiteral mem = none := by
  rw [tail_eq_done cpu sp succLiteral haltLiteral mem fn ha hf]
  exact ThumbReturn.doneTail_untagged_error cpu sp succLiteral haltLiteral mem savedLR target hn ha hlr ht htag

/-- Continue from the ordered body, using its final byte memory for both
saved-word and literal reads. -/
def fromFrame (mem : ThumbByteLoop.Memory) (readable : Word → Bool)
    (frame : Word) (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word) :
    Option (ThumbPop.Outcome × (ThumbStop.State × Word)) := do
  let body ← ThumbAddMemory.stackBodyFromFrame mem readable frame
  let exit ← tail {cpu with r0 := body.status} sp succLiteral haltLiteral
    (ThumbMemory.wordView body.mem readable)
  some (body, exit)

theorem fromFrame_resume (mem : ThumbByteLoop.Memory) (readable : Word → Bool)
    (frame : Word) (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (body : ThumbPop.Outcome) (fn savedLR slot target : Word)
    (hbody : ThumbAddMemory.stackBodyFromFrame mem readable frame = some body)
    (hz : body.status = 0) (ha : aligned sp)
    (hf : ThumbMemory.wordView body.mem readable sp = some fn)
    (hlr : ThumbMemory.wordView body.mem readable (sp + 4) = some savedLR)
    (hlit : ThumbMemory.wordView body.mem readable succLiteral = some slot)
    (hslot : aligned slot) (ht : ThumbMemory.wordView body.mem readable slot = some target)
    (htag : target.getLsbD 0 = true) :
    fromFrame mem readable frame cpu sp succLiteral haltLiteral = some (body, ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := target
        r1 := savedLR
        n := false
        z := true
        c := true
        v := false }, sp + 8)) := by
  unfold fromFrame
  rw [hbody]
  change (do
    let exit ← tail {cpu with r0 := body.status} sp succLiteral haltLiteral
      (ThumbMemory.wordView body.mem readable)
    some (body, exit)) = _
  rw [tail_eq_done _ _ _ _ _ fn ha hf,
    ThumbReturn.doneTail_success _ _ _ _ _ savedLR slot target hz ha hlr hlit hslot ht htag]
  rfl

/-- Run the ordered body, its tail, and the interpreter epilogue. Callers
use this projection only when the tail branches to `evm_halt`. -/
def haltFromFrame (mem : ThumbByteLoop.Memory) (readable : Word → Bool)
    (frame : Word) (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word) :
    Option ThumbReturn.Returned := do
  let (body, exit, sp') ← fromFrame mem readable frame cpu sp succLiteral haltLiteral
  if body.status = 0 then none else
    ThumbReturn.haltReturn exit frame sp' (ThumbMemory.wordView body.mem readable)

/-- The caller sees the body's error status, and the status store is a
four-byte update to the body's final memory. Saved words are post-body premises. -/
theorem haltFromFrame_returns (mem : ThumbByteLoop.Memory) (readable : Word → Bool)
    (frame : Word) (cpu : ThumbStop.State) (sp succLiteral haltLiteral halt : Word)
    (body : ThumbPop.Outcome) (saved : ThumbReturn.Saved) (fn savedLR old : Word)
    (hbody : ThumbAddMemory.stackBodyFromFrame mem readable frame = some body)
    (hn : body.status ≠ 0) (hsp : aligned sp)
    (hf : ThumbMemory.wordView body.mem readable sp = some fn)
    (hpop : ThumbMemory.wordView body.mem readable (sp + 4) = some savedLR)
    (hlit : ThumbMemory.wordView body.mem readable haltLiteral = some halt)
    (htag : halt.getLsbD 0 = true)
    (hwrite : ThumbMemory.wordView body.mem readable (frame + 80) = some old)
    (hread : readable (frame + 80) = true)
    (ha : aligned (frame + 80) ∧ aligned (sp + 8))
    (hs : ThumbReturn.stackMatch (ThumbMemory.wordView body.mem readable) (sp + 8) saved)
    (hne : ∀ i ∈ ([4, 8, 12, 16, 20] : List Word), sp + 8 + i ≠ frame + 80)
    (hreturn : saved.lr.getLsbD 0 = true) :
    haltFromFrame mem readable frame cpu sp succLiteral haltLiteral = some {
      status := body.status
      pc := saved.lr &&& 0xfffffffe
      sp := sp + 8 + 24
      r4 := saved.r4
      r5 := saved.r5
      r6 := saved.r6
      r7 := saved.r7
      memory := ThumbMemory.wordView
        (ThumbMemory.storeWord body.mem (frame + 80).toNat body.status) readable } := by
  let view := ThumbMemory.wordView body.mem readable
  let entry := {cpu with r0 := body.status}
  let exit := { entry with
    pc := halt &&& 0xfffffffe
    r1 := halt
    n := body.status.msb
    z := false
    c := true
    v := false }
  have htail : tail entry sp succLiteral haltLiteral view = some (exit, sp + 8) :=
    (tail_eq_done entry sp succLiteral haltLiteral view fn hsp hf).trans
      (ThumbReturn.doneTail_error entry sp succLiteral haltLiteral view savedLR halt hn hsp hpop hlit htag)
  have hexit : fromFrame mem readable frame cpu sp succLiteral haltLiteral = some (body, exit, sp + 8) := by
    unfold fromFrame
    rw [hbody]
    change (do let e ← tail entry sp succLiteral haltLiteral view; some (body, e)) = _
    rw [htail]
    rfl
  unfold haltFromFrame
  rw [hexit]
  change (if body.status = 0 then none else ThumbReturn.haltReturn exit frame (sp + 8) view) = _
  rw [ite_eq_right hn]
  rw [ThumbMemory.wordView_storeWord _ _ _ _ ha.1 hread]
  exact ThumbReturn.haltReturn_correct _ frame (sp + 8) view saved old hwrite ha hs hne hreturn

end PicoEvm.ThumbAddExit
