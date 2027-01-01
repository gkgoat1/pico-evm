module

public import EvmRef.Verification.ThumbMulAbi
public import EvmRef.Verification.ThumbMulStack
public import EvmRef.Verification.ThumbAddExit

@[expose] public section

namespace PicoEvm.ThumbMulExit

open ThumbReturn (Word aligned)
open ThumbByteLoop (Memory)
open ThumbMulAbi (callSp productSp)

/-- The projected MUL body and shared `evm_binop` tail. The handler's two
saved words and literal reads must be supplied by the caller. -/
def fromFrame (mem : Memory) (readable : Word → Bool)
    (frame handlerSp : Word) (cpu : ThumbStop.State) (succLiteral haltLiteral : Word) :
    Option (ThumbPop.Outcome × (ThumbStop.State × Word)) := do
  let body ← ThumbMulStack.frameBodyFromFrame mem readable frame (productSp handlerSp).toNat
  let exit ← ThumbAddExit.tail {cpu with r0 := body.status} (callSp handlerSp) succLiteral haltLiteral
    (ThumbMemory.wordView body.mem readable)
  some (body, exit)

/-- The successful body reaches the resolved tagged continuation and
restores the SP at handler entry. The saved LR is left in r1. -/
theorem fromFrame_resume (mem : Memory) (readable : Word → Bool)
    (frame handlerSp : Word) (cpu : ThumbStop.State) (succLiteral haltLiteral : Word)
    (body : ThumbPop.Outcome) (fn savedLR slot target : Word)
    (hbody : ThumbMulStack.frameBodyFromFrame mem readable frame (productSp handlerSp).toNat = some body)
    (hz : body.status = 0) (ha : aligned (callSp handlerSp))
    (hf : ThumbMemory.wordView body.mem readable (callSp handlerSp) = some fn)
    (hlr : ThumbMemory.wordView body.mem readable (callSp handlerSp + 4) = some savedLR)
    (hlit : ThumbMemory.wordView body.mem readable succLiteral = some slot)
    (hslot : aligned slot) (ht : ThumbMemory.wordView body.mem readable slot = some target)
    (htag : target.getLsbD 0 = true) :
    fromFrame mem readable frame handlerSp cpu succLiteral haltLiteral = some (body, ({ cpu with
      pc := target &&& 0xfffffffe, r0 := target, r1 := savedLR,
      n := false, z := true, c := true, v := false }, handlerSp)) := by
  unfold fromFrame
  rw [hbody]
  change (do
    let exit ← ThumbAddExit.tail {cpu with r0 := body.status} (callSp handlerSp) succLiteral haltLiteral
      (ThumbMemory.wordView body.mem readable)
    some (body, exit)) = _
  rw [ThumbAddExit.tail_eq_done _ _ _ _ _ fn ha hf,
    ThumbReturn.doneTail_success _ _ _ _ _ savedLR slot target hz ha hlr hlit hslot ht htag]
  simp only [Bind.bind, Option.bind, callSp, BitVec.sub_add_cancel]

/-- Run the interpreter epilogue only on a nonzero body status. The
resolved halt target is assumed to be the tagged `evm_halt` entry. -/
def haltFromFrame (mem : Memory) (readable : Word → Bool)
    (frame handlerSp : Word) (cpu : ThumbStop.State) (succLiteral haltLiteral : Word) :
    Option ThumbReturn.Returned := do
  let (body, exit, sp') ← fromFrame mem readable frame handlerSp cpu succLiteral haltLiteral
  if body.status = 0 then none else
    ThumbReturn.haltReturn exit frame sp' (ThumbMemory.wordView body.mem readable)

/-- An error (in particular short-stack status 3) survives the common
handler tail and epilogue. Register reads use the final body memory. -/
theorem haltFromFrame_returns (mem : Memory) (readable : Word → Bool)
    (frame handlerSp : Word) (cpu : ThumbStop.State) (succLiteral haltLiteral halt : Word)
    (body : ThumbPop.Outcome) (saved : ThumbReturn.Saved) (fn savedLR old : Word)
    (hbody : ThumbMulStack.frameBodyFromFrame mem readable frame (productSp handlerSp).toNat = some body)
    (hn : body.status ≠ 0) (hsp : aligned (callSp handlerSp))
    (hf : ThumbMemory.wordView body.mem readable (callSp handlerSp) = some fn)
    (hpop : ThumbMemory.wordView body.mem readable (callSp handlerSp + 4) = some savedLR)
    (hlit : ThumbMemory.wordView body.mem readable haltLiteral = some halt)
    (htag : halt.getLsbD 0 = true)
    (hwrite : ThumbMemory.wordView body.mem readable (frame + 80) = some old)
    (hread : readable (frame + 80) = true)
    (ha : aligned (frame + 80) ∧ aligned handlerSp)
    (hs : ThumbReturn.stackMatch (ThumbMemory.wordView body.mem readable) handlerSp saved)
    (hne : ∀ i ∈ ([4, 8, 12, 16, 20] : List Word), handlerSp + i ≠ frame + 80)
    (hreturn : saved.lr.getLsbD 0 = true) :
    haltFromFrame mem readable frame handlerSp cpu succLiteral haltLiteral = some {
      status := body.status, pc := saved.lr &&& 0xfffffffe, sp := handlerSp + 24,
      r4 := saved.r4, r5 := saved.r5, r6 := saved.r6, r7 := saved.r7,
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
  have htail := (ThumbAddExit.tail_eq_done entry (callSp handlerSp) succLiteral haltLiteral view fn hsp hf).trans
    (ThumbReturn.doneTail_error entry (callSp handlerSp) succLiteral haltLiteral view savedLR halt hn hsp hpop hlit htag)
  have hsp' : callSp handlerSp + 8 = handlerSp := BitVec.sub_add_cancel _ _
  rw [hsp'] at htail
  have hexit : fromFrame mem readable frame handlerSp cpu succLiteral haltLiteral = some (body, exit, handlerSp) := by
    unfold fromFrame
    rw [hbody]
    change (do let e ← ThumbAddExit.tail entry (callSp handlerSp) succLiteral haltLiteral view; some (body, e)) = _
    rw [htail]
    rfl
  unfold haltFromFrame
  rw [hexit]
  change (if body.status = 0 then none else ThumbReturn.haltReturn exit frame handlerSp view) = _
  rw [ite_eq_right hn, ThumbMemory.wordView_storeWord _ _ _ _ ha.1 hread]
  exact ThumbReturn.haltReturn_correct _ frame handlerSp view saved old hwrite ha hs hne hreturn

end PicoEvm.ThumbMulExit
