import EvmRef.Verification.ThumbPopHandler
import EvmRef.Verification.ThumbPushStack
import EvmRef.Verification.ThumbNotStack
import EvmRef.Verification.ThumbNotMatch
import EvmRef.Verification.ThumbNotDecode
import EvmRef.Verification.ThumbNotStage
import EvmRef.Verification.ThumbPushStage
import EvmRef.Verification.ThumbF1600Handler
import EvmRef.Verification.ThumbReturn
import EvmRef.Verification.StopRefinement

/-! Thumb `op_not` handler projection. `evm_unop` runs `pop1`, calls the
selected unary helper on scratch, `push_word`s the result, and `DONE`s. -/

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open PicoEvm.ThumbReturn (Word aligned)

namespace PicoEvm.ThumbNotHandler

/-- `op_not` body over byte memory: frame pop, in-place complement, push. -/
def notBody (mem : PicoEvm.ThumbByteLoop.Memory) (readable : Word → Bool)
    (frame scratch : Word) : Option PicoEvm.ThumbPop.Outcome := do
  let r ← PicoEvm.ThumbF1600.pop1FromFrame mem readable frame
  if r.status ≠ 0 then pure r else
    let after := PicoEvm.ThumbNotHelper.notWord r.mem scratch scratch
    PicoEvm.ThumbAddMemory.pushFromFrame after readable frame scratch

/-- Shared `evm_unop` tail over the body outcome. -/
def notDone (outcome : PicoEvm.ThumbPop.Outcome) (readable : Word → Bool)
    (cpu : PicoEvm.ThumbStop.State) (sp succLiteral haltLiteral : Word) :
    Option (PicoEvm.ThumbStop.State × Word) :=
  PicoEvm.ThumbReturn.doneTail { cpu with r0 := outcome.status } sp succLiteral haltLiteral
    (PicoEvm.ThumbMemory.wordView outcome.mem readable)

theorem notDone_success (outcome : PicoEvm.ThumbPop.Outcome) (readable : Word → Bool)
    (cpu : PicoEvm.ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (savedLR slot target : Word) (hz : outcome.status = 0) (ha : aligned sp)
    (hs : PicoEvm.ThumbMemory.wordView outcome.mem readable (sp + 4) = some savedLR)
    (hlit : PicoEvm.ThumbMemory.wordView outcome.mem readable succLiteral = some slot)
    (hslot : aligned slot)
    (ht : PicoEvm.ThumbMemory.wordView outcome.mem readable slot = some target)
    (htag : target.getLsbD 0 = true) :
    notDone outcome readable cpu sp succLiteral haltLiteral = some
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

theorem notDone_error (outcome : PicoEvm.ThumbPop.Outcome) (readable : Word → Bool)
    (cpu : PicoEvm.ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (savedLR target : Word) (hn : outcome.status ≠ 0) (ha : aligned sp)
    (hs : PicoEvm.ThumbMemory.wordView outcome.mem readable (sp + 4) = some savedLR)
    (hlit : PicoEvm.ThumbMemory.wordView outcome.mem readable haltLiteral = some target)
    (htag : target.getLsbD 0 = true) :
    notDone outcome readable cpu sp succLiteral haltLiteral = some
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

end PicoEvm.ThumbNotHandler

namespace PicoEvm.ThumbNotHandler

/-- Successful NOT handler: the body agrees with the extracted step and `DONE`
reaches the tagged continuation. Premises: the pop layout, the frame-word reads
after the pop, disjointness of the frame words and the slot from scratch, and
the exit reads after the push. -/
theorem not_success_to_continuation (m : evm_ref.Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 25#u8)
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
      (PicoEvm.ThumbNotHelper.notWord
        (PicoEvm.ThumbPop.popWordStore mem baseWord height (frame + 36).toNat scratch.toNat).mem
        scratch scratch) readable (frame + 36) = some (height - 1))
    (hcA : PicoEvm.ThumbMemory.wordView
      (PicoEvm.ThumbNotHelper.notWord
        (PicoEvm.ThumbPop.popWordStore mem baseWord height (frame + 36).toNat scratch.toNat).mem
        scratch scratch) readable (frame + 32) = some cap)
    (hbA : PicoEvm.ThumbMemory.wordView
      (PicoEvm.ThumbNotHelper.notWord
        (PicoEvm.ThumbPop.popWordStore mem baseWord height (frame + 36).toNat scratch.toNat).mem
        scratch scratch) readable (frame + 28) = some baseWord)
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
      notBody mem readable frame scratch = some outcome ∧
      outcome.status = 0 ∧ outcome.height.toNat = m'.stack.val.length ∧
      PicoEvm.ThumbPush.StackMatch outcome.mem baseWord.toNat m'.stack.val ∧
      notDone outcome readable cpu sp succLiteral haltLiteral = some exit ∧
      exit = ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := target
        r1 := savedLR
        n := false
        z := true
        c := true
        v := false}, sp + 8) := by
  sorry

end PicoEvm.ThumbNotHandler
