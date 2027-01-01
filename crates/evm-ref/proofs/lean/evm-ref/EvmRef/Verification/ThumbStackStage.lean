import EvmRef.Verification.ThumbAddMemory
import EvmRef.Verification.ThumbF1600Handler
import EvmRef.Verification.ThumbReturn

open PicoEvm.ThumbReturn (Word aligned)

namespace PicoEvm.ThumbStackStage

/-- A memory stage that touches disjoint byte ranges preserves the stack view. -/
theorem stackMatch_stage (before after : PicoEvm.ThumbByteLoop.Memory)
    (base : Nat) (words : List PicoEvm.AddReference.WordBytes)
    (ranges : List (Nat × Nat))
    (hstage : PicoEvm.ThumbF1600Handler.StagePreserves before after ranges)
    (hdisj : ∀ p ∈ ranges, PicoEvm.ThumbF1600.Disjoint p.1 p.2 base (32 * words.length))
    (hm : PicoEvm.ThumbPush.StackMatch before base words) :
    PicoEvm.ThumbPush.StackMatch after base words := by
  intro i w hw j
  have hi : i < words.length := by
    rw [List.getElem?_eq_some_iff] at hw
    exact hw.1
  have hq : base + 32 * i + j.val < base + 32 * words.length := by
    have hj := j.isLt
    have hli : i + 1 ≤ words.length := hi
    omega
  have hout : ∀ p ∈ ranges,
      base + 32 * i + j.val < p.1 ∨ p.1 + p.2 ≤ base + 32 * i + j.val := by
    intro p hp
    have hd := hdisj p hp
    unfold PicoEvm.ThumbF1600.Disjoint at hd
    rcases hd with hd | hd | hd | hd <;> omega
  have heq := hstage (base + 32 * i + j.val) hout
  rw [heq]
  exact hm i w hw j

end PicoEvm.ThumbStackStage
