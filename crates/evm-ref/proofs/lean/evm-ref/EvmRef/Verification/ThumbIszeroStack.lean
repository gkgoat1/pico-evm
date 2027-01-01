import EvmRef.Verification.ThumbStackStage
import EvmRef.Verification.ThumbIszeroHelper
import EvmRef.Verification.ThumbF1600Handler

namespace PicoEvm.ThumbIszeroStack

open PicoEvm.ThumbReturn (Word aligned)

/-- The in-place ISZERO helper preserves the existing stack words when the
scratch word is disjoint from the live stack. -/
theorem stack_preserved (mem : PicoEvm.ThumbByteLoop.Memory) (scratch : Word)
    (base : Nat) (words : List PicoEvm.AddReference.WordBytes)
    (hdisj : PicoEvm.ThumbF1600.Disjoint scratch.toNat 32 base (32 * words.length))
    (hm : PicoEvm.ThumbPush.StackMatch mem base words) :
    PicoEvm.ThumbPush.StackMatch
      (PicoEvm.ThumbIszeroHelper.iszeroWord mem scratch.toNat scratch.toNat) base words :=
  PicoEvm.ThumbStackStage.stackMatch_stage mem
    (PicoEvm.ThumbIszeroHelper.iszeroWord mem scratch.toNat scratch.toNat)
    base words [(scratch.toNat, 32)]
    (PicoEvm.ThumbIszeroHelper.iszeroStage mem scratch.toNat scratch.toNat)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl
      exact hdisj)
    hm

end PicoEvm.ThumbIszeroStack
