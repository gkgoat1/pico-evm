import EvmRef.Verification.ThumbF1600
import EvmRef.Verification.F1600Agreement

/-! Monolithic KECCAKF1600 handler composition. The handler-body proofs take
frame values, host callback results, and post-body reads as premises; this
module instantiates the remaining ABI seam: frame field reads, the `EvmHost`
function/user loads, and the host-callback contract. -/

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open PicoEvm.ThumbReturn (Word aligned)
open PicoEvm.ThumbF1600

namespace PicoEvm.ThumbF1600Handler

set_option maxHeartbeats 512000

abbrev Memory := ThumbByteLoop.Memory

/-- A word read survives every write range of the F1600 body. -/
def ReadSurvives (addr : Nat) (ranges : List (Nat × Nat)) : Prop :=
  ∀ k < 4, ∀ p ∈ ranges, addr + k < p.1 ∨ p.1 + p.2 ≤ addr + k

/-- Each stage preserves bytes outside every write range. -/
def StagePreserves (before after : Memory) (ranges : List (Nat × Nat)) : Prop :=
  ∀ i, (∀ p ∈ ranges, i < p.1 ∨ p.1 + p.2 ≤ i) → after i = before i

theorem pointwise_preserved (before after : Memory) (addr : Nat) (ranges : List (Nat × Nat))
    (hw : StagePreserves before after ranges) (hs : ReadSurvives addr ranges) :
    ∀ i < 4, after (addr + i) = before (addr + i) := by
  intro i hi
  have hout : ∀ p ∈ ranges, addr + i < p.1 ∨ p.1 + p.2 ≤ addr + i := by
    intro p hp
    exact hs i hi p hp
  exact hw (addr + i) hout

theorem wordView_survives (before after : Memory) (readable : Word → Bool) (addr : Word)
    (ranges : List (Nat × Nat)) (hw : StagePreserves before after ranges)
    (hs : ReadSurvives addr.toNat ranges) :
    ThumbMemory.wordView after readable addr = ThumbMemory.wordView before readable addr := by
  apply ThumbMemory.wordView_congr
  intro i hi
  exact pointwise_preserved before after addr.toNat ranges hw hs i hi

/-- The singleton-pop stage writes only the operand copy and the height word. -/
theorem popWordStore_pointwise (mem : Memory) (base height : Word) (heightAddr dst i : Nat)
    (hne : height ≠ 0)
    (hout : i < dst ∨ dst + 32 ≤ i)
    (hheight : i < heightAddr ∨ heightAddr + 4 ≤ i) :
    (ThumbPop.popWordStore mem base height heightAddr dst).mem i = mem i := by
  unfold ThumbPop.popWordStore
  rw [ite_eq_right hne]
  dsimp only
  have h1 : ThumbByteLoop.copy (ThumbMemory.storeWord mem heightAddr (height - 1)) dst
      (ThumbPush.slotAddress base (height - 1)).toNat 32 i =
      ThumbMemory.storeWord mem heightAddr (height - 1) i :=
    ThumbByteLoop.copy_outside _ _ _ _ _ hout
  rw [h1]
  exact ThumbMemory.storeWord_outside mem heightAddr (height - 1) i hheight

/-- The pop stage preserves bytes outside the operand copy and height word. -/
theorem popStage (mem : Memory) (base height : Word) (heightAddr scratch : Nat)
    (popped : ThumbPop.Outcome) (hdef : popped =
      ThumbPop.popWordStore mem base height heightAddr scratch)
    (hne : height ≠ 0) :
    StagePreserves mem popped.mem [(scratch, 32), (heightAddr, 4)] := by
  intro i hout
  rw [hdef]
  exact popWordStore_pointwise mem base height heightAddr scratch i hne
    (hout (scratch, 32) (by simp)) (hout (heightAddr, 4) (by simp))

/-- The offset store stage writes only scratch+224. -/
theorem storeStage (before after : Memory) (scratch : Nat) (low : Word)
    (h : after = ThumbMemory.storeWord before (scratch + 224) low) :
    StagePreserves before after [(scratch + 224, 4)] := by
  intro i hout
  rw [h]
  exact ThumbMemory.storeWord_outside before (scratch + 224) low i (hout (scratch + 224, 4) (by simp))

/-- Resident expansion zero-fills only the growth range at memoryBase+len. -/
theorem expandStage (stored expanded : Memory) (memoryBase cap len offset : Nat)
    (page : Nat → Nat → Word) (rounded : Nat)
    (hoffset : offset + 200 ≤ 8192) (hlen : len ≤ 8192)
    (hcap : rounded ≤ cap) (hround : rounded = EvmSpec.Memory.ceil32 (offset + 200))
    (h : expanded = (PicoEvm.ThumbF1600.mexpand stored memoryBase cap len offset 200 page).mem)
    (_hexpand : (PicoEvm.ThumbF1600.mexpand stored memoryBase cap len offset 200 page).status = 0) :
    StagePreserves stored expanded [(memoryBase + len, rounded - len)] := by
  intro i hout
  rw [h]
  have hcap' : EvmSpec.Memory.ceil32 (offset + 200) ≤ cap := hround ▸ hcap
  obtain ⟨_, _, hpoint⟩ := PicoEvm.ThumbF1600.mexpand_resident stored memoryBase cap len offset page
    hoffset hlen hcap'
  rw [← hround] at hpoint
  rw [hpoint]
  by_cases hg : memoryBase + len ≤ i ∧ i < memoryBase + rounded
  · exfalso
    have hrange : i < memoryBase + len ∨ memoryBase + len + (rounded - len) ≤ i :=
      hout (memoryBase + len, rounded - len) (by simp)
    omega
  · rw [ite_eq_right (by omega)]

/-- The host stage rewrites exactly the 200-byte state. -/
theorem hostStage (before after : Memory) (memoryBase offset : Nat)
    (permuted : Array U8 200#usize) (hhost : PicoEvm.ThumbF1600.HostWrite before after memoryBase offset permuted) :
    StagePreserves before after [(memoryBase + offset, 200)] := by
  intro i hout
  exact hhost.2 i (hout (memoryBase + offset, 200) (by simp))

/-- A union-disjoint read survives every stage of the success body. -/
theorem bodyReads (mem : Memory) (popped : ThumbPop.Outcome) (stored expanded after : Memory)
    (readable : Word → Bool) (addr : Word)
    (base height : Word) (heightAddr scratch memoryBase cap len : Nat)
    (low : Word) (rounded : Nat) (page : Nat → Nat → Word)
    (permuted : Array U8 200#usize)
    (hpopDef : popped = ThumbPop.popWordStore mem base height heightAddr scratch)
    (hne : height ≠ 0)
    (hstored : stored = ThumbMemory.storeWord popped.mem (scratch + 224) low)
    (hexpandDef : expanded = (PicoEvm.ThumbF1600.mexpand stored memoryBase cap len low.toNat 200 page).mem)
    (_hexpand : (PicoEvm.ThumbF1600.mexpand stored memoryBase cap len low.toNat 200 page).status = 0)
    (hcap : rounded ≤ cap) (hround : rounded = EvmSpec.Memory.ceil32 (low.toNat + 200))
    (hoffset : low.toNat + 200 ≤ 8192) (hlen : len ≤ 8192)
    (hhost : PicoEvm.ThumbF1600.HostWrite expanded after memoryBase low.toNat permuted)
    (hs1 : ReadSurvives addr.toNat [(scratch, 32), (heightAddr, 4)])
    (hs2 : ReadSurvives addr.toNat [(scratch + 224, 4)])
    (hs3 : ReadSurvives addr.toNat [(memoryBase + len, rounded - len)])
    (hs4 : ReadSurvives addr.toNat [(memoryBase + low.toNat, 200)]) :
    ThumbMemory.wordView after readable addr = ThumbMemory.wordView mem readable addr := by
  have h1 : StagePreserves mem popped.mem [(scratch, 32), (heightAddr, 4)] :=
    popStage mem base height heightAddr scratch popped hpopDef hne
  have h2 : StagePreserves popped.mem stored [(scratch + 224, 4)] := storeStage popped.mem stored scratch low hstored
  have h3 : StagePreserves stored expanded [(memoryBase + len, rounded - len)] :=
    expandStage stored expanded memoryBase cap len low.toNat page rounded hoffset hlen hcap hround
      hexpandDef _hexpand
  have h4 : StagePreserves expanded after [(memoryBase + low.toNat, 200)] :=
    hostStage expanded after memoryBase low.toNat permuted hhost
  rw [wordView_survives expanded after readable addr [(memoryBase + low.toNat, 200)] h4 hs4,
    wordView_survives stored expanded readable addr [(memoryBase + len, rounded - len)] h3 hs3,
    wordView_survives popped.mem stored readable addr [(scratch + 224, 4)] h2 hs2,
    wordView_survives mem popped.mem readable addr [(scratch, 32), (heightAddr, 4)] h1 hs1]

end PicoEvm.ThumbF1600Handler
