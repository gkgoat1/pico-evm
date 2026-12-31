import EvmRef.Verification.ThumbF1600Handler
import EvmRef.Verification.ThumbF1600
import EvmRef.Verification.F1600Agreement

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open PicoEvm.ThumbReturn (Word aligned)
open PicoEvm.ThumbF1600
open PicoEvm.ThumbF1600Handler

namespace PicoEvm.ThumbF1600HandlerMain

abbrev Memory := ThumbByteLoop.Memory

/-- The three exit reads survive the success body when disjoint from every
write range. -/
theorem exitReads (mem : Memory) (popped : ThumbPop.Outcome) (stored expanded after : Memory)
    (readable : Word → Bool)
    (base height : Word) (heightAddr scratch memoryBase cap len : Nat)
    (low : Word) (rounded : Nat) (page : Nat → Nat → Word) (permuted : Array U8 200#usize)
    (hpopDef : popped = ThumbPop.popWordStore mem base height heightAddr scratch)
    (hne : height ≠ 0)
    (hstored : stored = ThumbMemory.storeWord popped.mem (scratch + 224) low)
    (hexpandDef : expanded = (mexpand stored memoryBase cap len low.toNat 200 page).mem)
    (_hexpand : (mexpand stored memoryBase cap len low.toNat 200 page).status = 0)
    (hcap : rounded ≤ cap) (hround : rounded = EvmSpec.Memory.ceil32 (low.toNat + 200))
    (hoffset : low.toNat + 200 ≤ 8192) (hlen : len ≤ 8192)
    (hhost : HostWrite expanded after memoryBase low.toNat permuted)
    (addrs : List Word) (hsurv : ∀ a ∈ addrs,
      ReadSurvives a.toNat [(scratch, 32), (heightAddr, 4)] ∧
      ReadSurvives a.toNat [(scratch + 224, 4)] ∧
      ReadSurvives a.toNat [(memoryBase + len, rounded - len)] ∧
      ReadSurvives a.toNat [(memoryBase + low.toNat, 200)]) :
    ∀ a ∈ addrs, ThumbMemory.wordView after readable a = ThumbMemory.wordView mem readable a := by
  intro a ha
  obtain ⟨hs1, hs2, hs3, hs4⟩ := hsurv a ha
  exact bodyReads mem popped stored expanded after readable a base height heightAddr scratch
    memoryBase cap len low rounded page permuted hpopDef hne hstored hexpandDef _hexpand
    hcap hround hoffset hlen hhost hs1 hs2 hs3 hs4

end PicoEvm.ThumbF1600HandlerMain
