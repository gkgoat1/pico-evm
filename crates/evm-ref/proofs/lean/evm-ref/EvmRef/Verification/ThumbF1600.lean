import EvmRef.Verification.F1600Agreement
import EvmRef.Verification.ThumbPop
import EvmRef.Verification.ThumbJump

namespace PicoEvm.ThumbF1600

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open PicoEvm.ThumbReturn (Word aligned)

abbrev Memory := ThumbByteLoop.Memory

/-- `pop1` reloads the scratch pointer from the frame before entering the
single-pop frame projection. -/
def pop1FromFrame (mem : Memory) (readable : Word → Bool) (frame : Word) :
    Option ThumbPop.Outcome := do
  let scratch ← ThumbMemory.wordView mem readable (frame + 48)
  ThumbPop.popWordFromFrame mem readable frame scratch

theorem pop1FromFrame_empty (mem : Memory) (readable : Word → Bool)
    (frame scratch : Word)
    (hs : ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (hh : ThumbMemory.wordView mem readable (frame + 36) = some 0) :
    pop1FromFrame mem readable frame = some ⟨3, 0, mem⟩ := by
  unfold pop1FromFrame
  simp only [Bind.bind, Option.bind, hs]
  rw [ThumbPop.popWordFromFrame_empty mem readable frame scratch hh]

/-- The scratch load followed by `pop_word` is exactly the existing value-backed
single-pop transition, including its frame-height store. -/
theorem pop1FromFrame_eq (mem : Memory) (readable : Word → Bool)
    (frame scratch base height : Word)
    (hs : ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (hh : ThumbMemory.wordView mem readable (frame + 36) = some height)
    (hb : height ≠ 0 → ThumbMemory.wordView mem readable (frame + 28) = some base)
    (ha : aligned (frame + 36)) (hr : readable (frame + 36) = true) :
    pop1FromFrame mem readable frame = some
      (ThumbPop.popWordStore mem base height (frame + 36).toNat scratch.toNat) := by
  unfold pop1FromFrame
  simp only [Bind.bind, Option.bind, hs]
  rw [ThumbPop.popWordFromFrame_eq mem readable frame scratch base height hh hb ha hr]

/-- Two address ranges are disjoint; either may be empty. -/
def Disjoint (a n b m : Nat) : Prop :=
  n = 0 ∨ m = 0 ∨ a + n ≤ b ∨ b + m ≤ a

namespace Disjoint

theorem symm {a n b m : Nat} (h : Disjoint a n b m) : Disjoint b m a n := by
  unfold Disjoint at h ⊢
  rcases h with h | h | h | h <;> omega

theorem outside_left {a n b m i : Nat} (h : Disjoint a n b m)
    (hi : a ≤ i ∧ i < a + n) : i < b ∨ b + m ≤ i := by
  unfold Disjoint at h
  rcases h with h | h | h | h <;> omega

end Disjoint

/-- Layout needed by the F1600 singleton pop. The old stack includes the
popped top word; active EVM memory is based at `memoryBase`. -/
structure PopLayout (base : Nat) (height : Word) (heightAddr scratch memoryBase memoryLen : Nat) : Prop where
  scratch_stack : Disjoint scratch 32 base (32 * height.toNat)
  height_stack : Disjoint heightAddr 4 base (32 * height.toNat)
  height_scratch : Disjoint heightAddr 4 scratch 32
  scratch_memory : Disjoint scratch 32 memoryBase memoryLen
  height_memory : Disjoint heightAddr 4 memoryBase memoryLen

/-- A successful frame-backed singleton pop preserves the remaining stack and
active EVM memory, and copies the exact popped word into scratch. -/
theorem popWordStore_success (mem : Memory) (base height : Word)
    (heightAddr scratch memoryBase memoryLen : Nat)
    (pre : List ThumbPop.StackWord) (top : ThumbPop.StackWord)
    (hh : height.toNat = pre.length + 1)
    (hfit : base.toNat + 32 * height.toNat < 2^32)
    (hlayout : PopLayout base.toNat height heightAddr scratch memoryBase memoryLen)
    (hmatch : ThumbPush.StackMatch mem base.toNat (pre ++ [top])) :
    let r := ThumbPop.popWordStore mem base height heightAddr scratch
    r.status = 0 ∧ r.height.toNat = pre.length ∧
      ThumbPush.StackMatch r.mem base.toNat pre ∧
      ThumbPop.WordMatch r.mem scratch top ∧
      ∀ i, i < memoryLen → r.mem (memoryBase + i) = mem (memoryBase + i) := by
  have hne : height ≠ 0 := by
    intro hz
    rw [hz] at hh
    change 0 = pre.length + 1 at hh
    omega
  have hpos : (1 : Word) ≤ height := by
    change 1 ≤ height.toNat
    omega
  have hh' : (height - 1).toNat = pre.length := by
    rw [BitVec.toNat_sub_of_le hpos]
    change height.toNat - 1 = pre.length
    omega
  let src := (ThumbPush.slotAddress base (height - 1)).toNat
  have hsrc : src = base.toNat + 32 * pre.length := by
    exact (ThumbPush.slotAddress_toNat base (height - 1) (by omega)).trans (by rw [hh'])
  let saved := ThumbMemory.storeWord mem heightAddr (height - 1)
  let after := ThumbByteLoop.copy saved scratch src 32
  have hr : ThumbPop.popWordStore mem base height heightAddr scratch =
      ⟨0, height - 1, after⟩ := by
    unfold ThumbPop.popWordStore
    rw [ite_eq_right hne]
  dsimp only
  rw [hr]
  change 0 = 0 ∧ (height - 1).toNat = pre.length ∧
    ThumbPush.StackMatch after base.toNat pre ∧
    ThumbPop.WordMatch after scratch top ∧
    ∀ i, i < memoryLen → after (memoryBase + i) = mem (memoryBase + i)
  refine ⟨rfl, hh', ?_, ?_, ?_⟩
  · intro i w hi j
    have hiLen : i < pre.length := (List.getElem?_eq_some_iff.mp hi).1
    have haddr : base.toNat ≤ base.toNat + 32 * i + j.val ∧
        base.toNat + 32 * i + j.val < base.toNat + 32 * height.toNat := by
      have := j.isLt
      omega
    have houtCopy := hlayout.scratch_stack.symm.outside_left haddr
    have houtHeight := hlayout.height_stack.symm.outside_left haddr
    dsimp only [after, saved]
    rw [ThumbByteLoop.copy_outside saved scratch src 32 _ houtCopy]
    change ThumbMemory.storeWord mem heightAddr (height - 1)
      (base.toNat + 32 * i + j.val) = _
    rw [ThumbMemory.storeWord_outside mem heightAddr (height - 1) _ houtHeight]
    exact hmatch i w (by rwa [List.getElem?_append_left hiLen]) j
  · intro j
    have hcopy : scratch + 32 ≤ src ∨ src + 32 ≤ scratch := by
      have hd := hlayout.scratch_stack
      unfold Disjoint at hd
      rcases hd with h | h | h | h <;> omega
    have hsrcAddr : base.toNat ≤ src + j.val ∧
        src + j.val < base.toNat + 32 * height.toNat := by
      have := j.isLt
      omega
    have houtHeight := hlayout.height_stack.symm.outside_left hsrcAddr
    dsimp only [after, saved]
    rw [ThumbByteLoop.copy_at saved scratch src 32 _ hcopy,
      ite_eq_left (by omega : scratch ≤ scratch + j.val ∧ scratch + j.val < scratch + 32)]
    rw [show src + (scratch + j.val - scratch) = src + j.val by omega]
    change ThumbMemory.storeWord mem heightAddr (height - 1) (src + j.val) = _
    rw [ThumbMemory.storeWord_outside mem heightAddr (height - 1) _ houtHeight, hsrc]
    exact hmatch pre.length top (by simp) j
  · intro i hi
    have haddr : memoryBase ≤ memoryBase + i ∧ memoryBase + i < memoryBase + memoryLen := by
      omega
    have houtCopy := hlayout.scratch_memory.symm.outside_left haddr
    have houtHeight := hlayout.height_memory.symm.outside_left haddr
    dsimp only [after, saved]
    rw [ThumbByteLoop.copy_outside saved scratch src 32 _ houtCopy]
    change ThumbMemory.storeWord mem heightAddr (height - 1) (memoryBase + i) = _
    rw [ThumbMemory.storeWord_outside mem heightAddr (height - 1) _ houtHeight]

/-- Arithmetic projection of `evm_in_low`. Natural-number addition makes the
carry test explicit; callers supply the fitted-word bounds. -/
def inLow (offset length : Nat) : Word :=
  if length = 0 then 0 else
    if 2^32 ≤ offset + length ∨ 8192 < offset + length then 5 else 0

theorem inLow_f1600 (offset : Nat) (h : offset + 200 ≤ 8192) :
    inLow offset 200 = 0 := by
  unfold inLow
  rw [ite_eq_right (by decide : ¬200 = 0), ite_eq_right (by omega)]

/-- The byte effect of `evm_bzero` over a non-wrapping resident range. -/
def zeroRange (mem : Memory) (start count : Nat) (i : Nat) : BitVec 8 :=
  if start ≤ i ∧ i < start + count then 0 else mem i

theorem zeroRange_at (mem : Memory) (start count i : Nat)
    (h : start ≤ i ∧ i < start + count) : zeroRange mem start count i = 0 := by
  rw [zeroRange, ite_eq_left h]

theorem zeroRange_outside (mem : Memory) (start count i : Nat)
    (h : i < start ∨ start + count ≤ i) : zeroRange mem start count i = mem i := by
  rw [zeroRange, ite_eq_right (by omega)]

structure ExpandOutcome where
  status : Word
  mem : Memory
  len : Nat

/-- Instruction-level state projection of `evm_mexpand`. `memoryBase` is the
absolute address of logical EVM-memory byte zero. `page len rounded` models the
host op-4 result for growth beyond the resident window; cold bytes live outside
this byte-memory relation. Overflow and capacity failures return status 5.
The logical length is stored before the paging call, as in the assembly. -/
def mexpand (mem : Memory) (memoryBase cap len offset size : Nat)
    (page : Nat → Nat → Word) : ExpandOutcome :=
  if size = 0 then ⟨0, mem, len⟩ else
    let finish := offset + size
    if 2^32 ≤ finish then ⟨5, mem, len⟩ else
      let withRounding := finish + 31
      if 2^32 ≤ withRounding then ⟨5, mem, len⟩ else
        let rounded := withRounding / 32 * 32
        if cap < rounded then ⟨5, mem, len⟩ else
          if rounded ≤ len then ⟨0, mem, len⟩ else
            let zeroed := if len < 8192 then
              zeroRange mem (memoryBase + len) (min rounded 8192 - len) else mem
            let status := if rounded ≤ 8192 then 0 else page len rounded
            ⟨status, zeroed, rounded⟩

/-- On the resident F1600 path, expansion succeeds without calling the paging
callback, rounds to `ceil32 (offset + 200)`, and zeroes exactly the growth range. -/
theorem mexpand_resident (mem : Memory) (memoryBase cap len offset : Nat)
    (page : Nat → Nat → Word) (hoffset : offset + 200 ≤ 8192) (hlen : len ≤ 8192)
    (hcap : EvmSpec.Memory.ceil32 (offset + 200) ≤ cap) :
    let rounded := EvmSpec.Memory.ceil32 (offset + 200)
    let r := mexpand mem memoryBase cap len offset 200 page
    r.status = 0 ∧ r.len = max rounded len ∧
      ∀ i, r.mem i = if memoryBase + len ≤ i ∧ i < memoryBase + rounded then 0 else mem i := by
  let rounded := EvmSpec.Memory.ceil32 (offset + 200)
  have hroundLo : offset + 200 ≤ rounded := by
    simp [rounded, EvmSpec.Memory.ceil32, EvmSpec.ceilWords]
    omega
  have hroundHi : rounded ≤ 8192 := by
    simp [rounded, EvmSpec.Memory.ceil32, EvmSpec.ceilWords]
    omega
  have hroundEq : (offset + 200 + 31) / 32 * 32 = rounded := by
    rfl
  dsimp only
  unfold mexpand
  dsimp only
  rw [ite_eq_right (by decide : ¬200 = 0),
    ite_eq_right (by omega : ¬2^32 ≤ offset + 200),
    ite_eq_right (by omega : ¬2^32 ≤ offset + 200 + 31)]
  rw [hroundEq, ite_eq_right (by omega : ¬cap < rounded)]
  by_cases hgrow : rounded ≤ len
  · rw [ite_eq_left hgrow]
    refine ⟨rfl, (max_eq_right hgrow).symm, ?_⟩
    intro i
    rw [ite_eq_right (by omega)]
  · rw [ite_eq_right hgrow, ite_eq_left (by omega : len < 8192)]
    have hmin : min rounded 8192 = rounded := min_eq_left hroundHi
    rw [hmin, ite_eq_left hroundHi]
    refine ⟨rfl, (max_eq_left (by omega : len ≤ rounded)).symm, ?_⟩
    intro i
    dsimp only
    by_cases hi : memoryBase + len ≤ i ∧ i < memoryBase + rounded
    · rw [ite_eq_left hi, zeroRange_at _ _ _ _ (by omega)]
    · rw [ite_eq_right hi, zeroRange_outside _ _ _ _ (by omega)]

/-- Active reference bytes at an absolute firmware memory base. -/
def BytesMatch (mem : Memory) (memoryBase : Nat) (bytes : List U8) : Prop :=
  ∀ i, i < bytes.length → mem (memoryBase + i) = (bytes.getD i 0#u8).bv

/-- Resident expansion agrees with the reference's conditional `resize`: old
bytes are preserved, new bytes are zero, and both logical lengths are the
rounded maximum. -/
theorem mexpand_resident_agrees (mem : Memory) (memoryBase cap len offset : Nat)
    (page : Nat → Nat → Word) (v grown : List U8)
    (hoffset : offset + 200 ≤ 8192) (hlen : len ≤ 8192) (hlenBytes : v.length = len)
    (hcap : EvmSpec.Memory.ceil32 (offset + 200) ≤ cap)
    (hbefore : BytesMatch mem memoryBase v)
    (hgrown : grown = if EvmSpec.Memory.ceil32 (offset + 200) > v.length then
      v.resize (EvmSpec.Memory.ceil32 (offset + 200)) 0#u8 else v) :
    let r := mexpand mem memoryBase cap len offset 200 page
    BytesMatch r.mem memoryBase grown ∧ r.len = grown.length := by
  let rounded := EvmSpec.Memory.ceil32 (offset + 200)
  let r := mexpand mem memoryBase cap len offset 200 page
  change BytesMatch r.mem memoryBase grown ∧ r.len = grown.length
  obtain ⟨_, hrlen, hpoint⟩ := mexpand_resident mem memoryBase cap len offset page
    hoffset hlen hcap
  have hgrownLength : grown.length = max rounded len := by
    rw [PicoEvm.F1600Agreement.memoryGrow_length v rounded grown hgrown, hlenBytes]
  refine ⟨?_, hrlen.trans hgrownLength.symm⟩
  intro i hi
  have hiMax : i < max rounded len := by rwa [← hgrownLength]
  rw [hpoint (memoryBase + i)]
  by_cases hgrow : rounded > v.length
  · have hgrowLen : rounded > len := by rwa [← hlenBytes]
    have hmax : max rounded len = rounded := max_eq_left (by omega)
    rw [hgrown, ite_eq_left hgrow]
    by_cases hiOld : i < v.length
    · rw [PicoEvm.F1600Memory.listGetD_resize_of_lt v rounded i hiOld (by omega)]
      rw [ite_eq_right (by omega : ¬ (memoryBase + len ≤ memoryBase + i ∧
        memoryBase + i < memoryBase + rounded))]
      exact hbefore i hiOld
    · have hiRound : i < rounded := by rwa [hmax] at hiMax
      rw [PicoEvm.F1600Memory.listGetD_resize_of_ge v rounded i (by omega) hiRound]
      rw [ite_eq_left (by omega : memoryBase + len ≤ memoryBase + i ∧
        memoryBase + i < memoryBase + rounded)]
      rfl
  · have hnoGrowLen : rounded ≤ len := by
      rw [hlenBytes] at hgrow
      omega
    have hmax : max rounded len = len := max_eq_right hnoGrowLen
    rw [hgrown, ite_eq_right hgrow]
    rw [ite_eq_right (by omega : ¬ (memoryBase + len ≤ memoryBase + i ∧
      memoryBase + i < memoryBase + rounded))]
    apply hbefore i
    rw [hmax] at hiMax
    rwa [hlenBytes]

/-- Observable contract of the host F1600 `blx`: exactly 200 bytes at the
absolute state pointer are replaced, and every other byte is preserved. The
host implementation itself remains outside the proof boundary. -/
def HostWrite (before after : Memory) (memoryBase offset : Nat)
    (permuted : Array U8 200#usize) : Prop :=
  (∀ j, j < 200 → after (memoryBase + offset + j) =
    (permuted.val.getD j 0#u8).bv) ∧
  (∀ i, (i < memoryBase + offset ∨ memoryBase + offset + 200 ≤ i) →
    after i = before i)

/-- A host write satisfying `HostWrite` is exactly the extracted reference's
200-byte `writeFrom` loop on all active bytes. -/
theorem hostWrite_agrees (before after : Memory) (memoryBase offset : Nat)
    (permuted : Array U8 200#usize) (v v1 : List U8)
    (hbefore : BytesMatch before memoryBase v) (hbound : offset + 200 ≤ v.length)
    (hv1 : v1 = PicoEvm.F1600Reference.writeFrom offset permuted.val 0 v)
    (hhost : HostWrite before after memoryBase offset permuted) :
    BytesMatch after memoryBase v1 := by
  have hiv (i : Nat) (hi : i < v1.length) : i < v.length := by
    rwa [hv1, PicoEvm.F1600Memory.writeFrom_length] at hi
  intro i hi
  rw [hv1, PicoEvm.F1600Memory.writeFrom_getD offset permuted.val v i hbound]
  by_cases hwrite : offset ≤ i ∧ i < offset + 200
  · rw [ite_eq_left hwrite]
    have h := hhost.1 (i - offset) (by omega)
    rw [show memoryBase + offset + (i - offset) = memoryBase + i by omega] at h
    exact h
  · rw [ite_eq_right hwrite, hhost.2 (memoryBase + i) (by omega)]
    exact hbefore i (hiv i hi)

/-- A disjoint word store preserves the live stack relation. -/
theorem stackMatch_storeWord (mem : Memory) (base addr : Nat) (value : Word)
    (words : List ThumbPop.StackWord)
    (hdis : Disjoint addr 4 base (32 * words.length))
    (hm : ThumbPush.StackMatch mem base words) :
    ThumbPush.StackMatch (ThumbMemory.storeWord mem addr value) base words := by
  intro i w hi j
  have hiLen : i < words.length := (List.getElem?_eq_some_iff.mp hi).1
  have haddr : base ≤ base + 32 * i + j.val ∧
      base + 32 * i + j.val < base + 32 * words.length := by
    have := j.isLt
    omega
  have hout := hdis.symm.outside_left haddr
  rw [ThumbMemory.storeWord_outside mem addr value _ hout]
  exact hm i w hi j

/-- A disjoint word store preserves active reference bytes. -/
theorem bytesMatch_storeWord (mem : Memory) (memoryBase addr : Nat) (value : Word)
    (bytes : List U8) (hdis : Disjoint addr 4 memoryBase bytes.length)
    (hm : BytesMatch mem memoryBase bytes) :
    BytesMatch (ThumbMemory.storeWord mem addr value) memoryBase bytes := by
  intro i hi
  have haddr : memoryBase ≤ memoryBase + i ∧ memoryBase + i < memoryBase + bytes.length := by
    omega
  have hout := hdis.symm.outside_left haddr
  rw [ThumbMemory.storeWord_outside mem addr value _ hout]
  exact hm i hi

/-- Resident expansion preserves a live stack disjoint from its zero-fill. -/
theorem stackMatch_mexpand_resident (mem : Memory) (memoryBase cap len offset base : Nat)
    (page : Nat → Nat → Word) (words : List ThumbPop.StackWord)
    (hoffset : offset + 200 ≤ 8192) (hlen : len ≤ 8192)
    (hcap : EvmSpec.Memory.ceil32 (offset + 200) ≤ cap)
    (hdis : Disjoint (memoryBase + len)
      (EvmSpec.Memory.ceil32 (offset + 200) - len) base (32 * words.length))
    (hm : ThumbPush.StackMatch mem base words) :
    ThumbPush.StackMatch (mexpand mem memoryBase cap len offset 200 page).mem base words := by
  obtain ⟨_, _, hpoint⟩ := mexpand_resident mem memoryBase cap len offset page hoffset hlen hcap
  intro i w hi j
  have hiLen : i < words.length := (List.getElem?_eq_some_iff.mp hi).1
  have haddr : base ≤ base + 32 * i + j.val ∧
      base + 32 * i + j.val < base + 32 * words.length := by
    have := j.isLt
    omega
  have hout := hdis.symm.outside_left haddr
  rw [hpoint]
  rw [ite_eq_right (by
    by_cases hg : EvmSpec.Memory.ceil32 (offset + 200) ≤ len <;> omega)]
  exact hm i w hi j

/-- A host write preserves a live stack disjoint from the 200-byte state. -/
theorem stackMatch_host (before after : Memory) (memoryBase offset base : Nat)
    (permuted : Array U8 200#usize) (words : List ThumbPop.StackWord)
    (hdis : Disjoint (memoryBase + offset) 200 base (32 * words.length))
    (hhost : HostWrite before after memoryBase offset permuted)
    (hm : ThumbPush.StackMatch before base words) :
    ThumbPush.StackMatch after base words := by
  intro i w hi j
  have hiLen : i < words.length := (List.getElem?_eq_some_iff.mp hi).1
  have haddr : base ≤ base + 32 * i + j.val ∧
      base + 32 * i + j.val < base + 32 * words.length := by
    have := j.isLt
    omega
  have hout := hdis.symm.outside_left haddr
  rw [hhost.2 _ hout]
  exact hm i w hi j

/-- The scratch+224 offset store is reloaded unchanged when expansion's
zero-fill is disjoint from that word. -/
theorem load_mexpand_resident_offset (mem : Memory) (memoryBase cap len offset scratch : Nat)
    (page : Nat → Nat → Word) (low : Word)
    (hoffset : offset + 200 ≤ 8192) (hlen : len ≤ 8192)
    (hcap : EvmSpec.Memory.ceil32 (offset + 200) ≤ cap)
    (hdis : Disjoint (memoryBase + len) (EvmSpec.Memory.ceil32 (offset + 200) - len)
      (scratch + 224) 4) :
    ThumbMemory.load
      (mexpand (ThumbMemory.storeWord mem (scratch + 224) low)
        memoryBase cap len offset 200 page).mem (scratch + 224) = low := by
  let stored := ThumbMemory.storeWord mem (scratch + 224) low
  let expanded := mexpand stored memoryBase cap len offset 200 page
  obtain ⟨_, _, hpoint⟩ := mexpand_resident stored memoryBase cap len offset page hoffset hlen hcap
  have hload : ThumbMemory.load expanded.mem (scratch + 224) =
      ThumbMemory.load stored (scratch + 224) := by
    unfold ThumbMemory.load
    have hout (k : Nat) (hk : k < 4) : ¬ (memoryBase + len ≤ scratch + 224 + k ∧
        scratch + 224 + k < memoryBase + EvmSpec.Memory.ceil32 (offset + 200)) := by
      have haddr : scratch + 224 ≤ scratch + 224 + k ∧
          scratch + 224 + k < scratch + 224 + 4 := by omega
      have ho := hdis.symm.outside_left haddr
      by_cases hg : EvmSpec.Memory.ceil32 (offset + 200) ≤ len <;> omega
    change ThumbMemory.load (mexpand stored memoryBase cap len offset 200 page).mem
      (scratch + 224) = _
    unfold ThumbMemory.load
    rw [hpoint (scratch + 224 + 3), hpoint (scratch + 224 + 2),
      hpoint (scratch + 224 + 1), hpoint (scratch + 224)]
    rw [ite_eq_right (hout 3 (by decide)), ite_eq_right (hout 2 (by decide)),
      ite_eq_right (hout 1 (by decide)), ite_eq_right (hout 0 (by decide))]
  change ThumbMemory.load expanded.mem (scratch + 224) = low
  rw [hload]
  exact ThumbMemory.load_store_same mem (scratch + 224) low

/-- An accepted extracted decoder result is exactly the fit flag and low word
returned by `evm_fit_u32`. -/
theorem fitU32_of_dest (mem : Memory) (scratch : Nat) (word : AddReference.WordBytes)
    (offset : Usize) (hword : ThumbPop.WordMatch mem scratch word)
    (hdest : evm_ref.dest_index word = ok (.Some offset)) :
    (ThumbJump.fitU32 mem scratch).1 = true ∧
      (ThumbJump.fitU32 mem scratch).2.toNat = offset.val := by
  let fit := ThumbJump.fitU32 mem scratch
  change fit.1 = true ∧ fit.2.toNat = offset.val
  have h := ThumbJump.fitU32_agrees mem scratch word hword
  rw [hdest] at h
  change ok (core.option.Option.Some offset) = if fit.1 = true then
    ok (core.option.Option.Some (UScalar.cast .Usize (⟨fit.2⟩ : U32))) else
      ok core.option.Option.None at h
  by_cases hf : fit.1 = true
  · rw [ite_eq_left hf] at h
    have ho := Option.some.inj (RustM.ok_injective h)
    have hval := congrArg UScalar.val ho
    rw [UScalar.cast_val_eq] at hval
    have hbits : 2^32 ≤ 2^UScalarTy.Usize.numBits := by
      change 2^32 ≤ 2^System.Platform.numBits
      rcases System.Platform.numBits_eq with hh | hh
      · rw [hh]
      · rw [hh]
        decide
    have hmod : fit.2.toNat % 2^UScalarTy.Usize.numBits = fit.2.toNat :=
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le fit.2.isLt hbits)
    change offset.val = fit.2.toNat % 2^UScalarTy.Usize.numBits at hval
    rw [hmod] at hval
    exact ⟨hf, hval.symm⟩
  · rw [ite_eq_right hf] at h
    have ho := RustM.ok_injective h
    cases ho

/-- The offset word stored at scratch+224 after a successful fit. -/
def storedOffset (popped : ThumbPop.Outcome) (scratch : Nat) : Memory :=
  ThumbMemory.storeWord popped.mem (scratch + 224) (ThumbJump.fitU32 popped.mem scratch).2

/-- Expansion of the offset-stored memory at the fitted low-word offset. -/
def expandedBody (popped : ThumbPop.Outcome) (scratch memoryBase cap len : Nat)
    (page : Nat → Nat → Word) : ExpandOutcome :=
  mexpand (storedOffset popped scratch) memoryBase cap len
    (ThumbJump.fitU32 popped.mem scratch).2.toNat 200 page

/-- All non-alias conditions needed to compose the post-pop body with the
reference frame. `memoryLen` is the old active EVM-memory length. -/
structure BodyLayout (base memoryBase len scratch : Nat) (low : Word)
    (words : List ThumbPop.StackWord) (memoryLen : Nat) : Prop where
  offsetStack : Disjoint (scratch + 224) 4 base (32 * words.length)
  offsetMemory : Disjoint (scratch + 224) 4 memoryBase memoryLen
  expandStack : Disjoint (memoryBase + len) (EvmSpec.Memory.ceil32 (low.toNat + 200) - len)
    base (32 * words.length)
  expandOffset : Disjoint (memoryBase + len) (EvmSpec.Memory.ceil32 (low.toNat + 200) - len)
    (scratch + 224) 4
  hostStack : Disjoint (memoryBase + low.toNat) 200 base (32 * words.length)

structure BodyOutcome where
  status : Word
  mem : Memory
  len : Nat
  height : Word
  offset : Word

/-- Nonzero host returns become `ST_HOST` (8), while zero continues through
`DONE`. -/
def mapHostStatus (status : Word) : Word :=
  if status = 0 then 0 else 8

theorem mapHostStatus_zero : mapHostStatus 0 = 0 := by
  rw [mapHostStatus, ite_eq_left rfl]

theorem mapHostStatus_error {status : Word} (h : status ≠ 0) :
    mapHostStatus status = 8 := by
  rw [mapHostStatus, ite_eq_right h]

/-- Post-pop body of `op_keccakf`. Frame values are explicit parameters; the
caller supplies their post-store reads and access layout. The offset is stored
at scratch+224 and reloaded after expansion, matching the assembly. -/
def bodyAfterPop (popped : ThumbPop.Outcome) (scratch memoryBase cap len : Nat)
    (page : Nat → Nat → Word) (after : Memory) (hostStatus : Word) : BodyOutcome :=
  let fit := ThumbJump.fitU32 popped.mem scratch
  if fit.1 then
    let low := fit.2
    let offsetAddr := scratch + 224
    let stored := ThumbMemory.storeWord popped.mem offsetAddr low
    let expanded := mexpand stored memoryBase cap len low.toNat 200 page
    if expanded.status ≠ 0 then
      ⟨expanded.status, expanded.mem, expanded.len, popped.height, low⟩
    else
      let offset := ThumbMemory.load expanded.mem offsetAddr
      if inLow offset.toNat 200 ≠ 0 then
        ⟨5, expanded.mem, expanded.len, popped.height, offset⟩
      else
        ⟨mapHostStatus hostStatus, after, expanded.len, popped.height, offset⟩
  else
    ⟨5, popped.mem, len, popped.height, fit.2⟩

/-- The complete successful resident body equation, including offset store and
reload, expansion, low-window check, and host-status mapping. -/
theorem bodyAfterPop_eq_success (popped : ThumbPop.Outcome) (scratch memoryBase cap len : Nat)
    (page : Nat → Nat → Word) (after : Memory)
    (hfit : (ThumbJump.fitU32 popped.mem scratch).1 = true)
    (hoffset : (ThumbJump.fitU32 popped.mem scratch).2.toNat + 200 ≤ 8192)
    (hlen : len ≤ 8192)
    (hcap : EvmSpec.Memory.ceil32
      ((ThumbJump.fitU32 popped.mem scratch).2.toNat + 200) ≤ cap)
    (hdis : Disjoint (memoryBase + len) (EvmSpec.Memory.ceil32
      ((ThumbJump.fitU32 popped.mem scratch).2.toNat + 200) - len) (scratch + 224) 4) :
    bodyAfterPop popped scratch memoryBase cap len page after 0 =
      ⟨0, after, (mexpand (ThumbMemory.storeWord popped.mem (scratch + 224)
        (ThumbJump.fitU32 popped.mem scratch).2) memoryBase cap len
        (ThumbJump.fitU32 popped.mem scratch).2.toNat 200 page).len,
        popped.height, (ThumbJump.fitU32 popped.mem scratch).2⟩ := by
  let fit := ThumbJump.fitU32 popped.mem scratch
  let low := fit.2
  let stored := ThumbMemory.storeWord popped.mem (scratch + 224) low
  let expanded := mexpand stored memoryBase cap len low.toNat 200 page
  have hexpand : expanded.status = 0 :=
    (mexpand_resident stored memoryBase cap len low.toNat page hoffset hlen hcap).1
  have hload : ThumbMemory.load expanded.mem (scratch + 224) = low :=
    load_mexpand_resident_offset popped.mem memoryBase cap len low.toNat scratch page low
      hoffset hlen hcap hdis
  change bodyAfterPop popped scratch memoryBase cap len page after 0 =
    ⟨0, after, expanded.len, popped.height, low⟩
  dsimp only [fit, low, stored, expanded] at *
  have hinlow : inLow (ThumbJump.fitU32 popped.mem scratch).2.toNat 200 = 0 :=
    inLow_f1600 _ hoffset
  simp [bodyAfterPop, hfit, hexpand, hload, hinlow, mapHostStatus]

/-- A nonzero fit result takes the handler's status-5 branch. -/
theorem bodyAfterPop_fit_error (popped : ThumbPop.Outcome) (scratch memoryBase cap len : Nat)
    (page : Nat → Nat → Word) (after : Memory) (hostStatus : Word)
    (hfit : (ThumbJump.fitU32 popped.mem scratch).1 = false) :
    (bodyAfterPop popped scratch memoryBase cap len page after hostStatus).status = 5 := by
  simp [bodyAfterPop, hfit]

/-- Expansion failures preserve the helper's nonzero status. -/
theorem bodyAfterPop_expand_error (popped : ThumbPop.Outcome) (scratch memoryBase cap len : Nat)
    (page : Nat → Nat → Word) (after : Memory) (hostStatus : Word)
    (hfit : (ThumbJump.fitU32 popped.mem scratch).1 = true)
    (hexpand : (expandedBody popped scratch memoryBase cap len page).status ≠ 0) :
    (bodyAfterPop popped scratch memoryBase cap len page after hostStatus).status =
      (expandedBody popped scratch memoryBase cap len page).status := by
  have hexpand' : (mexpand (ThumbMemory.storeWord popped.mem (scratch + 224)
      (ThumbJump.fitU32 popped.mem scratch).2) memoryBase cap len
      (ThumbJump.fitU32 popped.mem scratch).2.toNat 200 page).status ≠ 0 := hexpand
  unfold bodyAfterPop
  rw [ite_eq_left hfit]
  dsimp only
  rw [ite_eq_left hexpand']
  rfl

/-- A failed post-expansion low-window check returns status 5. -/
theorem bodyAfterPop_inLow_error (popped : ThumbPop.Outcome) (scratch memoryBase cap len : Nat)
    (page : Nat → Nat → Word) (after : Memory) (hostStatus : Word)
    (hfit : (ThumbJump.fitU32 popped.mem scratch).1 = true)
    (hexpand : (expandedBody popped scratch memoryBase cap len page).status = 0)
    (hinlow : inLow (ThumbMemory.load
      (expandedBody popped scratch memoryBase cap len page).mem (scratch + 224)).toNat 200 ≠ 0) :
    (bodyAfterPop popped scratch memoryBase cap len page after hostStatus).status = 5 := by
  have hexpand' : (mexpand (ThumbMemory.storeWord popped.mem (scratch + 224)
      (ThumbJump.fitU32 popped.mem scratch).2) memoryBase cap len
      (ThumbJump.fitU32 popped.mem scratch).2.toNat 200 page).status = 0 := hexpand
  have hinlow' : inLow (ThumbMemory.load (mexpand
      (ThumbMemory.storeWord popped.mem (scratch + 224) (ThumbJump.fitU32 popped.mem scratch).2)
      memoryBase cap len (ThumbJump.fitU32 popped.mem scratch).2.toNat 200 page).mem
      (scratch + 224)).toNat 200 ≠ 0 := hinlow
  unfold bodyAfterPop
  rw [ite_eq_left hfit]
  dsimp only
  rw [ite_eq_right (by simp [hexpand'])]
  rw [ite_eq_left hinlow']

/-- A nonzero host result maps to status 8 after all earlier checks succeed. -/
theorem bodyAfterPop_host_error (popped : ThumbPop.Outcome) (scratch memoryBase cap len : Nat)
    (page : Nat → Nat → Word) (after : Memory) (hostStatus : Word)
    (hfit : (ThumbJump.fitU32 popped.mem scratch).1 = true)
    (hexpand : (expandedBody popped scratch memoryBase cap len page).status = 0)
    (hinlow : inLow (ThumbMemory.load
      (expandedBody popped scratch memoryBase cap len page).mem (scratch + 224)).toNat 200 = 0)
    (hn : hostStatus ≠ 0) :
    (bodyAfterPop popped scratch memoryBase cap len page after hostStatus).status = 8 := by
  have hexpand' : (mexpand (ThumbMemory.storeWord popped.mem (scratch + 224)
      (ThumbJump.fitU32 popped.mem scratch).2) memoryBase cap len
      (ThumbJump.fitU32 popped.mem scratch).2.toNat 200 page).status = 0 := hexpand
  have hinlow' : inLow (ThumbMemory.load (mexpand
      (ThumbMemory.storeWord popped.mem (scratch + 224) (ThumbJump.fitU32 popped.mem scratch).2)
      memoryBase cap len (ThumbJump.fitU32 popped.mem scratch).2.toNat 200 page).mem
      (scratch + 224)).toNat 200 = 0 := hinlow
  unfold bodyAfterPop
  rw [ite_eq_left hfit]
  dsimp only
  rw [ite_eq_right (by simp [hexpand'])]
  rw [ite_eq_right (by simp [hinlow'])]
  rw [mapHostStatus_error hn]

/-- The successful post-pop Thumb body and extracted reference produce the
same stack, active memory, logical length, height, and reloaded offset. Gas and
the EvmSpec side remain in `F1600Agreement`; the native handler is unmetered. -/
theorem bodyAfterPop_agrees (m : evm_ref.MemoryMachine)
    (permuted : Array U8 200#usize) (word : AddReference.WordBytes)
    (m1 : evm_ref.Machine) (offset : Usize) (popped : ThumbPop.Outcome)
    (scratch memoryBase cap len base : Nat) (pre : List ThumbPop.StackWord)
    (page : Nat → Nat → Word) (after : Memory)
    (hrun : m.machine.status = .Running)
    (hpc : m.machine.pc.val < m.machine.code.val.length)
    (hop : m.machine.code.val[m.machine.pc.val] = 33#u8)
    (hpop : evm_ref.pop m.machine = ok (.Ok word, m1))
    (hdest : evm_ref.dest_index word = ok (.Some offset))
    (hoffset : offset.val + 200 ≤ 8192) (hlen : len ≤ 8192)
    (hlenBytes : m.memory.val.length = len)
    (hcap : EvmSpec.Memory.ceil32 (offset.val + 200) ≤ cap)
    (hgas : 60 + (EvmSpec.Memory.extend m.memory.val.length [(offset.val, 200)]).1 ≤ m.gas.val)
    (hpcNext : m1.pc.val + 1 ≤ Usize.max)
    (hword : ThumbPop.WordMatch popped.mem scratch word)
    (hstack : ThumbPush.StackMatch popped.mem base pre)
    (hheight : popped.height.toNat = pre.length)
    (hmem : BytesMatch popped.mem memoryBase m.memory.val)
    (hstackRef : m1.stack.val = pre)
    (hlayout : BodyLayout base memoryBase len scratch
      (ThumbJump.fitU32 popped.mem scratch).2 pre m.memory.val.length)
    (hhost : HostWrite (expandedBody popped scratch memoryBase cap len page).mem after
      memoryBase (ThumbJump.fitU32 popped.mem scratch).2.toNat permuted) :
    ∃ m', evm_ref.step_f1600 m permuted = ok (.Running, m') ∧
      let outcome := bodyAfterPop popped scratch memoryBase cap len page after 0
      outcome.status = 0 ∧ outcome.mem = after ∧
      outcome.len = m'.memory.val.length ∧
      outcome.height.toNat = m'.machine.stack.val.length ∧
      ThumbPush.StackMatch outcome.mem base m'.machine.stack.val ∧
      BytesMatch outcome.mem memoryBase m'.memory.val ∧
      outcome.offset = (ThumbJump.fitU32 popped.mem scratch).2 := by
  obtain ⟨hfit, hlow⟩ := fitU32_of_dest popped.mem scratch word offset hword hdest
  have hoffsetLow : (ThumbJump.fitU32 popped.mem scratch).2.toNat + 200 ≤ 8192 := by
    rwa [hlow]
  have hcapLow : EvmSpec.Memory.ceil32
      ((ThumbJump.fitU32 popped.mem scratch).2.toNat + 200) ≤ cap := by
    rwa [hlow]
  have hcurrent : m.memory.val.length ≤ 8192 := by rwa [hlenBytes]
  obtain ⟨rounded, _cost, gas', v, v1, pc, hrounded, _hcost, hv, hv1, _hpc, _hgas, hstep⟩ :=
    PicoEvm.F1600Reference.step_f1600_success m permuted word m1 offset
      hrun hpc hop hpop hdest hoffset hcurrent hgas hpcNext
  let fit := ThumbJump.fitU32 popped.mem scratch
  let low := fit.2
  let stored := storedOffset popped scratch
  let expanded := expandedBody popped scratch memoryBase cap len page
  let roundedNat := EvmSpec.Memory.ceil32 (low.toNat + 200)
  have hroundedLow : rounded.val = roundedNat := by
    dsimp only [roundedNat, low, fit]
    rw [hrounded, hlow]
  have hvLow : v.val = if roundedNat > m.memory.val.length then
      m.memory.val.resize roundedNat 0#u8 else m.memory.val := by
    rw [← hroundedLow]
    exact hv
  have hmemStored : BytesMatch stored memoryBase m.memory.val := by
    exact bytesMatch_storeWord popped.mem memoryBase (scratch + 224) low m.memory.val
      hlayout.offsetMemory hmem
  obtain ⟨hmemExpanded, hlenExpanded⟩ := mexpand_resident_agrees
    stored memoryBase cap len low.toNat page m.memory.val v.val
    hoffsetLow hlen hlenBytes hcapLow hmemStored hvLow
  change BytesMatch expanded.mem memoryBase v.val at hmemExpanded
  change expanded.len = v.val.length at hlenExpanded
  have hvLen : v.val.length = max roundedNat m.memory.val.length :=
    PicoEvm.F1600Agreement.memoryGrow_length m.memory.val roundedNat v.val hvLow
  have hroundLo : low.toNat + 200 ≤ roundedNat := by
    dsimp only [roundedNat]
    simp [EvmSpec.Memory.ceil32, EvmSpec.ceilWords]
    omega
  have hboundGrow : low.toNat + 200 ≤ v.val.length := by rw [hvLen]; omega
  have hv1Low : v1.val = PicoEvm.F1600Reference.writeFrom low.toNat permuted.val 0 v.val := by
    dsimp only [low, fit]
    rw [hlow]
    exact hv1
  have hmemFinal : BytesMatch after memoryBase v1.val :=
    hostWrite_agrees expanded.mem after memoryBase low.toNat permuted v.val v1.val
      hmemExpanded hboundGrow hv1Low hhost
  have hstackStored : ThumbPush.StackMatch stored base pre :=
    stackMatch_storeWord popped.mem base (scratch + 224) low pre hlayout.offsetStack hstack
  have hstackExpanded : ThumbPush.StackMatch expanded.mem base pre :=
    stackMatch_mexpand_resident stored memoryBase cap len low.toNat base page pre
      hoffsetLow hlen hcapLow hlayout.expandStack hstackStored
  have hstackFinal : ThumbPush.StackMatch after base pre :=
    stackMatch_host expanded.mem after memoryBase low.toNat base permuted pre
      hlayout.hostStack hhost hstackExpanded
  have hbody := bodyAfterPop_eq_success popped scratch memoryBase cap len page after
    hfit hoffsetLow hlen hcapLow hlayout.expandOffset
  change bodyAfterPop popped scratch memoryBase cap len page after 0 =
    ⟨0, after, expanded.len, popped.height, low⟩ at hbody
  let m' : evm_ref.MemoryMachine :=
    { machine := { m1 with pc := pc, status := .Running }, memory := v1, gas := gas' }
  refine ⟨m', hstep, ?_⟩
  dsimp only
  rw [hbody]
  dsimp only [m']
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, rfl⟩
  · exact hlenExpanded.trans (by rw [hv1Low, PicoEvm.F1600Memory.writeFrom_length])
  · rw [hheight, hstackRef]
  · rw [hstackRef]
    exact hstackFinal
  · exact hmemFinal

/-- Full handler body through the post-pop scratch reload. Missing frame words
block the projection with `none`; host memory and status are explicit inputs. -/
def body (mem : Memory) (readable : Word → Bool) (frame : Word)
    (memoryBase cap len : Nat) (page : Nat → Nat → Word)
    (after : Memory) (hostStatus : Word) :
    Option BodyOutcome := do
  let popped ← pop1FromFrame mem readable frame
  if popped.status ≠ 0 then
    pure ⟨popped.status, popped.mem, len, popped.height, 0⟩
  else
    let scratch ← ThumbMemory.wordView popped.mem readable (frame + 48)
    pure (bodyAfterPop popped scratch.toNat memoryBase cap len page after hostStatus)

/-- Full successful handler-body agreement from the initial frame through
`pop1`, fit, offset store/reload, expansion, low-window check, and host write. -/
theorem body_agrees (m : evm_ref.MemoryMachine)
    (permuted : Array U8 200#usize) (word : AddReference.WordBytes) (offset : Usize)
    (mem : Memory) (readable : Word → Bool) (frame scratch baseWord height : Word)
    (popped : ThumbPop.Outcome)
    (hpopDef : popped = ThumbPop.popWordStore mem baseWord height
      (frame + 36).toNat scratch.toNat)
    (memoryBase cap len : Nat) (pre : List ThumbPop.StackWord)
    (page : Nat → Nat → Word) (after : Memory)
    (hrun : m.machine.status = .Running)
    (hpc : m.machine.pc.val < m.machine.code.val.length)
    (hop : m.machine.code.val[m.machine.pc.val] = 33#u8)
    (hdest : evm_ref.dest_index word = ok (.Some offset))
    (hs : m.machine.stack.val = pre ++ [word])
    (hh : height.toNat = pre.length + 1)
    (hfitAddr : baseWord.toNat + 32 * height.toNat < 2^32)
    (hoffset : offset.val + 200 ≤ 8192) (hlen : len ≤ 8192)
    (hlenBytes : m.memory.val.length = len)
    (hcap : EvmSpec.Memory.ceil32 (offset.val + 200) ≤ cap)
    (hgas : 60 + (EvmSpec.Memory.extend m.memory.val.length [(offset.val, 200)]).1 ≤ m.gas.val)
    (hpcNext : m.machine.pc.val + 1 ≤ Usize.max)
    (hsFrame : ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (hhFrame : ThumbMemory.wordView mem readable (frame + 36) = some height)
    (hbFrame : height ≠ 0 → ThumbMemory.wordView mem readable (frame + 28) = some baseWord)
    (haHeight : aligned (frame + 36)) (hrHeight : readable (frame + 36) = true)
    (hpopLayout : PopLayout baseWord.toNat height (frame + 36).toNat scratch.toNat
      memoryBase m.memory.val.length)
    (hscratchFrame : Disjoint scratch.toNat 32 (frame + 48).toNat 4)
    (hheightFrame : Disjoint (frame + 36).toNat 4 (frame + 48).toNat 4)
    (hmatch : ThumbPush.StackMatch mem baseWord.toNat (pre ++ [word]))
    (hmem : BytesMatch mem memoryBase m.memory.val)
    (hlayout : BodyLayout baseWord.toNat memoryBase len scratch.toNat
      (ThumbJump.fitU32 popped.mem scratch.toNat).2 pre m.memory.val.length)
    (hhost : HostWrite (expandedBody popped scratch.toNat memoryBase cap len page).mem after
      memoryBase (ThumbJump.fitU32 popped.mem scratch.toNat).2.toNat permuted) :
    ∃ m' outcome, evm_ref.step_f1600 m permuted = ok (.Running, m') ∧
      body mem readable frame memoryBase cap len page after 0 = some outcome ∧
      outcome.status = 0 ∧ outcome.mem = after ∧
      outcome.len = m'.memory.val.length ∧
      outcome.height.toNat = m'.machine.stack.val.length ∧
      ThumbPush.StackMatch outcome.mem baseWord.toNat m'.machine.stack.val ∧
      BytesMatch outcome.mem memoryBase m'.memory.val ∧
      outcome.offset = (ThumbJump.fitU32 popped.mem scratch.toNat).2 := by
  obtain ⟨stk, hstk, hpopRef⟩ := PicoEvm.StopRefinement.pop_last m.machine pre word hs
  have hpop1 : pop1FromFrame mem readable frame = some popped := by
    rw [hpopDef]
    exact pop1FromFrame_eq mem readable frame scratch baseWord height
      hsFrame hhFrame hbFrame haHeight hrHeight
  obtain ⟨hstatus, hheightPop, hstackPop, hwordPop, hmemPop⟩ :=
    popWordStore_success mem baseWord height (frame + 36).toNat scratch.toNat
      memoryBase m.memory.val.length pre word hh hfitAddr hpopLayout hmatch
  rw [← hpopDef] at hstatus hheightPop hstackPop hwordPop hmemPop
  let layoutFrame : PopLayout baseWord.toNat height (frame + 36).toNat scratch.toNat
      (frame + 48).toNat 4 :=
    { scratch_stack := hpopLayout.scratch_stack
      height_stack := hpopLayout.height_stack
      height_scratch := hpopLayout.height_scratch
      scratch_memory := hscratchFrame
      height_memory := hheightFrame }
  have hpopFrame := popWordStore_success mem baseWord height (frame + 36).toNat scratch.toNat
    (frame + 48).toNat 4 pre word hh hfitAddr layoutFrame hmatch
  rw [← hpopDef] at hpopFrame
  have hscratchAfter : ThumbMemory.wordView popped.mem readable (frame + 48) = some scratch := by
    have hc := ThumbMemory.wordView_congr mem popped.mem readable (frame + 48)
      (fun i hi => hpopFrame.2.2.2.2 i hi)
    rw [hc, hsFrame]
  have hmemPopped : BytesMatch popped.mem memoryBase m.memory.val := by
    intro i hi
    exact (hmemPop i hi).trans (hmem i hi)
  have hbody : body mem readable frame memoryBase cap len page after 0 =
      some (bodyAfterPop popped scratch.toNat memoryBase cap len page after 0) := by
    unfold body
    rw [hpop1]
    simp only [Bind.bind, Option.bind]
    rw [ite_eq_right (by simp [hstatus])]
    rw [hscratchAfter]
    rfl
  obtain ⟨m', hstep, hout⟩ := bodyAfterPop_agrees m permuted word
    { m.machine with stack := stk } offset popped scratch.toNat memoryBase cap len baseWord.toNat
    pre page after hrun hpc hop hpopRef hdest hoffset hlen hlenBytes hcap hgas hpcNext
    hwordPop hstackPop hheightPop hmemPopped hstk hlayout hhost
  exact ⟨m', bodyAfterPop popped scratch.toNat memoryBase cap len page after 0,
    hstep, hbody, hout⟩

/-- Empty-stack entry stops in `pop1` with status 3 before any offset, memory,
or host effect. -/
theorem body_underflow (mem : Memory) (readable : Word → Bool) (frame scratch : Word)
    (memoryBase cap len : Nat) (page : Nat → Nat → Word) (after : Memory) (hostStatus : Word)
    (hsFrame : ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (hhFrame : ThumbMemory.wordView mem readable (frame + 36) = some 0) :
    body mem readable frame memoryBase cap len page after hostStatus =
      some ⟨3, mem, len, 0, 0⟩ := by
  unfold body
  rw [pop1FromFrame_empty mem readable frame scratch hsFrame hhFrame]
  simp only [Bind.bind, Option.bind, pure]
  rfl

/-- `DONE` over the final body byte memory. -/
def doneFromBody (outcome : BodyOutcome) (readable : Word → Bool)
    (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word) :
    Option (ThumbStop.State × Word) :=
  ThumbReturn.doneTail { cpu with r0 := outcome.status } sp succLiteral haltLiteral
    (ThumbMemory.wordView outcome.mem readable)

theorem doneFromBody_success (outcome : BodyOutcome) (readable : Word → Bool)
    (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (savedLR slot target : Word) (hz : outcome.status = 0) (ha : aligned sp)
    (hs : ThumbMemory.wordView outcome.mem readable (sp + 4) = some savedLR)
    (hlit : ThumbMemory.wordView outcome.mem readable succLiteral = some slot)
    (hslot : aligned slot)
    (ht : ThumbMemory.wordView outcome.mem readable slot = some target)
    (htag : target.getLsbD 0 = true) :
    doneFromBody outcome readable cpu sp succLiteral haltLiteral = some
      ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := target
        r1 := savedLR
        n := false
        z := true
        c := true
        v := false}, sp + 8) := by
  exact ThumbReturn.doneTail_success { cpu with r0 := outcome.status } sp succLiteral
    haltLiteral (ThumbMemory.wordView outcome.mem readable) savedLR slot target hz ha hs
    hlit hslot ht htag

theorem doneFromBody_error (outcome : BodyOutcome) (readable : Word → Bool)
    (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (savedLR target : Word) (hn : outcome.status ≠ 0) (ha : aligned sp)
    (hs : ThumbMemory.wordView outcome.mem readable (sp + 4) = some savedLR)
    (hlit : ThumbMemory.wordView outcome.mem readable haltLiteral = some target)
    (htag : target.getLsbD 0 = true) :
    doneFromBody outcome readable cpu sp succLiteral haltLiteral = some
      ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := outcome.status
        r1 := target
        n := outcome.status.msb
        z := false
        c := true
        v := false}, sp + 8) := by
  exact ThumbReturn.doneTail_error { cpu with r0 := outcome.status } sp succLiteral
    haltLiteral (ThumbMemory.wordView outcome.mem readable) savedLR target hn ha hs hlit htag

/-- Full handler body followed by `DONE`. -/
def handler (mem : Memory) (readable : Word → Bool) (frame : Word)
    (memoryBase cap len : Nat) (page : Nat → Nat → Word) (after : Memory) (hostStatus : Word)
    (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word) :
    Option (BodyOutcome × (ThumbStop.State × Word)) := do
  let outcome ← body mem readable frame memoryBase cap len page after hostStatus
  let exit ← doneFromBody outcome readable cpu sp succLiteral haltLiteral
  pure (outcome, exit)

/-- Compose a proved successful body and reference step with the exact `DONE`
continuation. -/
theorem handler_success (m : evm_ref.MemoryMachine) (permuted : Array U8 200#usize)
    (mem : Memory) (readable : Word → Bool) (frame : Word)
    (memoryBase cap len : Nat) (page : Nat → Nat → Word) (after : Memory)
    (outcome : BodyOutcome) (m' : evm_ref.MemoryMachine)
    (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (savedLR slot target : Word)
    (hstep : evm_ref.step_f1600 m permuted = ok (.Running, m'))
    (hbody : body mem readable frame memoryBase cap len page after 0 = some outcome)
    (hz : outcome.status = 0) (ha : aligned sp)
    (hs : ThumbMemory.wordView outcome.mem readable (sp + 4) = some savedLR)
    (hlit : ThumbMemory.wordView outcome.mem readable succLiteral = some slot)
    (hslot : aligned slot)
    (ht : ThumbMemory.wordView outcome.mem readable slot = some target)
    (htag : target.getLsbD 0 = true) :
    ∃ exit, evm_ref.step_f1600 m permuted = ok (.Running, m') ∧
      handler mem readable frame memoryBase cap len page after 0 cpu sp succLiteral haltLiteral =
        some (outcome, exit) ∧
      exit = ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := target
        r1 := savedLR
        n := false
        z := true
        c := true
        v := false}, sp + 8) := by
  let exit := ({ cpu with
    pc := target &&& 0xfffffffe
    r0 := target
    r1 := savedLR
    n := false
    z := true
    c := true
    v := false}, sp + 8)
  refine ⟨exit, hstep, ?_, rfl⟩
  unfold handler
  rw [hbody]
  simp only [Bind.bind, Option.bind]
  rw [doneFromBody_success outcome readable cpu sp succLiteral haltLiteral
    savedLR slot target hz ha hs hlit hslot ht htag]
  rfl

/-- Compose any nonzero body result with the exact `DONE` halt entry. -/
theorem handler_error (mem : Memory) (readable : Word → Bool) (frame : Word)
    (memoryBase cap len : Nat) (page : Nat → Nat → Word) (after : Memory) (hostStatus : Word)
    (outcome : BodyOutcome) (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (savedLR target : Word)
    (hbody : body mem readable frame memoryBase cap len page after hostStatus = some outcome)
    (hn : outcome.status ≠ 0) (ha : aligned sp)
    (hs : ThumbMemory.wordView outcome.mem readable (sp + 4) = some savedLR)
    (hlit : ThumbMemory.wordView outcome.mem readable haltLiteral = some target)
    (htag : target.getLsbD 0 = true) :
    ∃ exit, handler mem readable frame memoryBase cap len page after hostStatus
        cpu sp succLiteral haltLiteral = some (outcome, exit) ∧
      exit = ({ cpu with
        pc := target &&& 0xfffffffe
        r0 := outcome.status
        r1 := target
        n := outcome.status.msb
        z := false
        c := true
        v := false}, sp + 8) := by
  let exit := ({ cpu with
    pc := target &&& 0xfffffffe
    r0 := outcome.status
    r1 := target
    n := outcome.status.msb
    z := false
    c := true
    v := false}, sp + 8)
  refine ⟨exit, ?_, rfl⟩
  unfold handler
  rw [hbody]
  simp only [Bind.bind, Option.bind]
  rw [doneFromBody_error outcome readable cpu sp succLiteral haltLiteral
    savedLR target hn ha hs hlit htag]
  rfl

/-- End-to-end empty-stack agreement across EvmSpec, the extracted reference,
the Thumb body, and `DONE`. -/
theorem handler_underflow (m : evm_ref.MemoryMachine) (s : EvmSpec.State)
    (permuted : Array U8 200#usize) (mem : Memory) (readable : Word → Bool)
    (frame scratch : Word) (memoryBase cap len : Nat) (page : Nat → Nat → Word)
    (after : Memory) (cpu : ThumbStop.State) (sp succLiteral haltLiteral : Word)
    (savedLR target : Word) (hrun : m.machine.status = .Running)
    (hfork : s.fork.isAtLeast .HEGOTA = true)
    (hpc : m.machine.pc.val < m.machine.code.val.length)
    (hop : m.machine.code.val[m.machine.pc.val] = 33#u8)
    (hmatch : PicoEvm.F1600Agreement.MemoryFrameMatch m s) (hs : m.machine.stack.val = [])
    (hsFrame : ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (hhFrame : ThumbMemory.wordView mem readable (frame + 36) = some 0)
    (ha : aligned sp) (hsSaved : ThumbMemory.wordView mem readable (sp + 4) = some savedLR)
    (hlit : ThumbMemory.wordView mem readable haltLiteral = some target)
    (htag : target.getLsbD 0 = true) :
    let outcome : BodyOutcome := ⟨3, mem, len, 0, 0⟩
    let m' : evm_ref.MemoryMachine :=
      { m with machine := { m.machine with status := .Underflow }, gas := 0#u64 }
    EvmSpec.step s = .error .stackUnderflow ∧
      evm_ref.step_f1600 m permuted = ok (.Underflow, m') ∧
      ∃ exit, handler mem readable frame memoryBase cap len page after 0
          cpu sp succLiteral haltLiteral = some (outcome, exit) ∧
        exit = ({ cpu with
          pc := target &&& 0xfffffffe
          r0 := 3
          r1 := target
          n := (3 : Word).msb
          z := false
          c := true
          v := false}, sp + 8) := by
  obtain ⟨hmodel, href⟩ := PicoEvm.F1600Agreement.f1600_underflow_agreement
    m s permuted hrun hfork hpc hop hmatch hs
  have hbody := body_underflow mem readable frame scratch memoryBase cap len page after 0
    hsFrame hhFrame
  let outcome : BodyOutcome := ⟨3, mem, len, 0, 0⟩
  have hn : outcome.status ≠ 0 := by
    change (3 : Word) ≠ 0
    decide
  obtain ⟨exit, hexit, heq⟩ := handler_error mem readable frame memoryBase cap len page after 0
    outcome cpu sp succLiteral haltLiteral savedLR target hbody hn ha hsSaved hlit htag
  exact ⟨hmodel, href, exit, hexit, heq⟩

end PicoEvm.ThumbF1600
