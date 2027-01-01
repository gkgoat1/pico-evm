import EvmRef.Verification.ThumbStackStage
import EvmRef.Verification.ThumbNotStage
import EvmRef.Verification.ThumbNotHelper
import EvmRef.Verification.ThumbF1600Handler

namespace PicoEvm.ThumbNotStack

open PicoEvm.ThumbReturn (Word aligned)

/-- The in-place complement preserves the existing stack words when the scratch
word is disjoint from the live stack. -/
theorem stack_preserved (mem : PicoEvm.ThumbByteLoop.Memory) (scratch : Word)
    (base : Nat) (words : List PicoEvm.AddReference.WordBytes)
    (hdisj : PicoEvm.ThumbF1600.Disjoint scratch.toNat 32 base (32 * words.length))
    (hm : PicoEvm.ThumbPush.StackMatch mem base words) :
    PicoEvm.ThumbPush.StackMatch (PicoEvm.ThumbNotHelper.notWord mem scratch scratch) base words :=
  PicoEvm.ThumbStackStage.stackMatch_stage mem (PicoEvm.ThumbNotHelper.notWord mem scratch scratch)
    base words [(scratch.toNat, 32)] (PicoEvm.ThumbNotStage.notStage mem scratch)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl
      exact hdisj)
    hm

end PicoEvm.ThumbNotStack
