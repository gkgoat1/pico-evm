import EvmRef.Verification.ThumbPopHandler
import EvmRef.Verification.ThumbLogicHelper
import EvmRef.Verification.ThumbLogicMatch
import EvmRef.Verification.ThumbAddMemory
import EvmRef.Verification.ThumbF1600Handler
import EvmRef.Verification.ThumbReturn
import EvmRef.Verification.StopRefinement

/-! Body and `DONE` tail of the Thumb binary logic handlers
(`op_and` 0x16, `op_or` 0x17, `op_xor` 0x18). `evm_binop` pops two
operands, calls the logic helper on scratch, pushes the result, and routes the
status through `DONE`. -/

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open PicoEvm.ThumbReturn (Word aligned)

namespace PicoEvm.ThumbLogicBody

/-- Binary logic handler body over byte memory: two pops, in-place logic
helper, push. -/
noncomputable def logicBody (op : BitVec 8 → BitVec 8 → BitVec 8)
    (mem : PicoEvm.ThumbByteLoop.Memory) (readable : Word → Bool)
    (frame scratch : Word) : Option PicoEvm.ThumbPop.Outcome := do
  let r ← PicoEvm.ThumbPop.pop2FromFrame mem readable frame
  if r.status ≠ 0 then pure r else
    let after := PicoEvm.ThumbLogicHelper.logicWord op r.mem scratch scratch (scratch + 32)
    PicoEvm.ThumbAddMemory.pushFromFrame after readable frame scratch

/-- Shared `evm_binop` tail over the body outcome. -/
def logicDone (outcome : PicoEvm.ThumbPop.Outcome) (readable : Word → Bool)
    (cpu : PicoEvm.ThumbStop.State) (sp succLiteral haltLiteral : Word) :
    Option (PicoEvm.ThumbStop.State × Word) :=
  PicoEvm.ThumbReturn.doneTail { cpu with r0 := outcome.status } sp succLiteral haltLiteral
    (PicoEvm.ThumbMemory.wordView outcome.mem readable)

theorem logicDone_success (outcome : PicoEvm.ThumbPop.Outcome) (readable : Word → Bool)
    (cpu : PicoEvm.ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (savedLR slot target : Word) (hz : outcome.status = 0) (ha : aligned sp)
    (hs : PicoEvm.ThumbMemory.wordView outcome.mem readable (sp + 4) = some savedLR)
    (hlit : PicoEvm.ThumbMemory.wordView outcome.mem readable succLiteral = some slot)
    (hslot : aligned slot)
    (ht : PicoEvm.ThumbMemory.wordView outcome.mem readable slot = some target)
    (htag : target.getLsbD 0 = true) :
    logicDone outcome readable cpu sp succLiteral haltLiteral = some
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

theorem logicDone_error (outcome : PicoEvm.ThumbPop.Outcome) (readable : Word → Bool)
    (cpu : PicoEvm.ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (savedLR target : Word) (hn : outcome.status ≠ 0) (ha : aligned sp)
    (hs : PicoEvm.ThumbMemory.wordView outcome.mem readable (sp + 4) = some savedLR)
    (hlit : PicoEvm.ThumbMemory.wordView outcome.mem readable haltLiteral = some target)
    (htag : target.getLsbD 0 = true) :
    logicDone outcome readable cpu sp succLiteral haltLiteral = some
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

end PicoEvm.ThumbLogicBody
