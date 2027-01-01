import EvmRef.Verification.ThumbPop
import EvmRef.Verification.ThumbNotHelper
import EvmRef.Verification.ThumbNotDecode
import EvmRef.Verification.ThumbF1600Handler

open PicoEvm.ThumbReturn (Word aligned)

namespace PicoEvm.ThumbNotMatch

/-- The in-place complement turns the scratch word into the complemented word
bytes. -/
theorem wordMatch_not (mem : PicoEvm.ThumbByteLoop.Memory) (scratchW : Word) (scratch : Nat)
    (top : PicoEvm.ThumbPop.StackWord)
    (hscratch : scratch = scratchW.toNat)
    (h : PicoEvm.ThumbPop.WordMatch mem scratch top) :
    PicoEvm.ThumbPop.WordMatch
      (PicoEvm.ThumbNotHelper.notWord mem scratchW scratchW) scratch
      (PicoEvm.ThumbNotDecode.complementWord top) := by
  intro j
  have hside : (PicoEvm.ThumbNotHelper.notWord mem scratchW scratchW) (scratch + j.val)
      = 255 - mem (scratch + j.val) := by
    rw [PicoEvm.ThumbNotHelper.notWord_at mem scratchW scratchW (scratch + j.val) (Or.inr (Or.inr rfl))]
    rw [ite_eq_left ⟨by rw [hscratch]; omega, by rw [hscratch]; omega⟩]
    congr 1
    rw [hscratch, Nat.add_sub_cancel_left]
  rw [hside, h j]
  have hcomp : (PicoEvm.ThumbNotDecode.complementWord top).val[j.val]'(by simp) =
      Aeneas.Std.U8.ofNat (255 - (top.val[j.val]'(by simp)).bv.toNat)
        (PicoEvm.ThumbNotDecode.hbproof (top.val[j.val]'(by simp))) := by
    simp [PicoEvm.ThumbNotDecode.complementWord, Aeneas.Std.Array.from_val]
  rw [hcomp]
  exact (PicoEvm.ThumbNotDecode.byte_compl (top.val[j.val]'(by simp)) _).symm

end PicoEvm.ThumbNotMatch
