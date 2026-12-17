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

end PicoEvm.ThumbAddExit
