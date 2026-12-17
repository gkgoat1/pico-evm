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

end PicoEvm.ThumbAddExit
