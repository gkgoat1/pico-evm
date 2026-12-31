import EvmRef.Verification.ThumbNotHelper
import EvmRef.Verification.ThumbF1600Handler
import EvmRef.Verification.ThumbReturn

open PicoEvm.ThumbReturn (Word aligned)

namespace PicoEvm.ThumbNotStage

theorem notStage (mem : PicoEvm.ThumbByteLoop.Memory) (scratch : Word) :
    PicoEvm.ThumbF1600Handler.StagePreserves mem (PicoEvm.ThumbNotHelper.notWord mem scratch scratch)
      [(scratch.toNat, 32)] := by
  intro i hout
  rw [PicoEvm.ThumbNotHelper.notWord_at mem scratch scratch i (Or.inr (Or.inr rfl))]
  rcases hout (scratch.toNat, 32) (by simp) with h | h
  · rw [ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega)]

end PicoEvm.ThumbNotStage
