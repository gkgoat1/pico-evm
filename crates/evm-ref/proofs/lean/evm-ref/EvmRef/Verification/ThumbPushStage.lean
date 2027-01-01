import EvmRef.Verification.ThumbAddMemory
import EvmRef.Verification.ThumbF1600Handler
import EvmRef.Verification.ThumbReturn

open PicoEvm.ThumbReturn (Word aligned)

namespace PicoEvm.ThumbPushStage

theorem pushStage (mem : PicoEvm.ThumbByteLoop.Memory) (readable : Word → Bool)
    (frame scratch base height cap : Word)
    (hh : PicoEvm.ThumbMemory.wordView mem readable (frame + 36) = some height)
    (hc : PicoEvm.ThumbMemory.wordView mem readable (frame + 32) = some cap)
    (hb : ¬ cap ≤ height → PicoEvm.ThumbMemory.wordView mem readable (frame + 28) = some base)
    (hd : let dst := (PicoEvm.ThumbPush.slotAddress base height).toNat
      (frame + 36).toNat + 4 ≤ dst ∨ dst + 32 ≤ (frame + 36).toNat)
    (hroom : ¬ cap ≤ height)
    (hsep : (PicoEvm.ThumbPush.slotAddress base height).toNat + 32 ≤ scratch.toNat ∨
      scratch.toNat + 32 ≤ (PicoEvm.ThumbPush.slotAddress base height).toNat) :
    PicoEvm.ThumbF1600Handler.StagePreserves mem
      (PicoEvm.ThumbAddMemory.saveHeight
        { status := 0, height := height + 1,
          mem := PicoEvm.ThumbByteLoop.copy mem (PicoEvm.ThumbPush.slotAddress base height).toNat scratch.toNat 32 }
        (frame + 36).toNat).mem
      [((PicoEvm.ThumbPush.slotAddress base height).toNat, 32), ((frame + 36).toNat, 4)] := by
  intro i hout
  have hslot : i < (PicoEvm.ThumbPush.slotAddress base height).toNat ∨
      (PicoEvm.ThumbPush.slotAddress base height).toNat + 32 ≤ i := by
    have := hout ((PicoEvm.ThumbPush.slotAddress base height).toNat, 32) (by simp)
    exact this
  have hframe : i < (frame + 36).toNat ∨ (frame + 36).toNat + 4 ≤ i := by
    have := hout ((frame + 36).toNat, 4) (by simp)
    exact this
  simp only [PicoEvm.ThumbAddMemory.saveHeight]
  have hcopy : PicoEvm.ThumbByteLoop.copy mem (PicoEvm.ThumbPush.slotAddress base height).toNat scratch.toNat 32 i = mem i :=
    PicoEvm.ThumbByteLoop.copy_outside mem (PicoEvm.ThumbPush.slotAddress base height).toNat scratch.toNat 32 i hslot
  have hsw : PicoEvm.ThumbMemory.storeWord (PicoEvm.ThumbByteLoop.copy mem (PicoEvm.ThumbPush.slotAddress base height).toNat scratch.toNat 32) (frame + 36).toNat (height + 1) i
      = PicoEvm.ThumbByteLoop.copy mem (PicoEvm.ThumbPush.slotAddress base height).toNat scratch.toNat 32 i :=
    PicoEvm.ThumbMemory.storeWord_outside _ (frame + 36).toNat _ i hframe
  rw [hsw, hcopy]
end PicoEvm.ThumbPushStage