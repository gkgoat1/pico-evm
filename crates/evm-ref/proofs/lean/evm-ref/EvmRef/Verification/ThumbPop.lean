module

public import EvmRef.Verification.ThumbPush
public import EvmRef.Verification.ThumbMemory

@[expose] public section

namespace PicoEvm.ThumbPop

open ThumbPush (StackMatch slotAddress slotAddress_toNat)
open ThumbByteLoop (Memory copy copy_at)

abbrev Word := BitVec 32
abbrev StackWord := AddReference.WordBytes

/-- Byte reads from a single 32-byte EVM word. -/
def WordMatch (mem : Memory) (addr : Nat) (w : StackWord) : Prop :=
  ∀ j : Fin 32, mem (addr + j.val) = (w.val[j.val]'(by simp)).bv

structure Outcome where
  status : Word
  height : Word
  mem : Memory

/-- `pop_word` after the frame loads. The height result represents the
frame update; the byte memory represents only the operand data. -/
def popWord (mem : Memory) (base height : Word) (dst : Nat) : Outcome :=
  if height = 0 then ⟨3, height, mem⟩ else
    let height' := height - 1
    ⟨0, height', copy mem dst (slotAddress base height').toNat 32⟩

/-- `pop2` stops on failure of its first or second `pop_word`. -/
def pop2 (mem : Memory) (base height : Word) (scratch : Nat) : Outcome :=
  let first := popWord mem base height scratch
  if first.status = 0 then popWord first.mem base first.height (scratch + 32)
  else first

private theorem popWord_copy (mem : Memory) (base height : Word) (dst : Nat)
    (pre : List StackWord) (top : StackWord)
    (hh : height.toNat = pre.length + 1)
    (hfit : base.toNat + 32 * height.toNat < 2^32)
    (hsep : dst + 32 ≤ base.toNat ∨ base.toNat + 32 * height.toNat ≤ dst)
    (hmatch : StackMatch mem base.toNat (pre ++ [top])) :
    let r := popWord mem base height dst
    r.status = 0 ∧ r.height.toNat = pre.length ∧ StackMatch r.mem base.toNat pre ∧
      WordMatch r.mem dst top ∧
      (∀ i, (i < dst ∨ dst + 32 ≤ i) → r.mem i = mem i) := by
  have hpos : (1 : Word) ≤ height := by change 1 ≤ height.toNat; omega
  have hne : height ≠ 0 := by intro hz; rw [hz] at hh; change 0 = pre.length + 1 at hh; omega
  have hh' : (height - 1).toNat = pre.length := by
    rw [BitVec.toNat_sub_of_le hpos]
    change height.toNat - 1 = pre.length
    omega
  have ha := slotAddress_toNat base (height - 1) (by omega)
  let src := (slotAddress base (height - 1)).toNat
  have hsrc : src = base.toNat + 32 * pre.length := ha.trans (by rw [hh'])
  have hd : dst + 32 ≤ src ∨ src + 32 ≤ dst := by omega
  have hout (i : Nat) (hi : i < dst ∨ dst + 32 ≤ i) : copy mem dst src 32 i = mem i := by
    rw [copy_at _ _ _ _ _ hd, ite_eq_right (by omega)]
  simp only [popWord, ite_eq_right hne]
  refine ⟨True.intro, hh', ?_, ?_, hout⟩
  · intro i w hw j
    have hi := (List.getElem?_eq_some_iff.mp hw).1
    have hj := j.isLt
    rw [hout _ (by omega)]
    exact hmatch i w (by rwa [List.getElem?_append_left hi]) j
  · intro j
    have hj := j.isLt
    change copy mem dst src 32 (dst + j.val) = _
    rw [copy_at _ _ _ _ _ hd, ite_eq_left (by omega), show dst + j.val - dst = j.val by omega, hsrc]
    apply hmatch pre.length top _ j
    simp

/-- Successful `pop2` copies top then second, preserves the remaining live
stack and does not change memory outside the two scratch slots. -/
theorem pop2_success (mem : Memory) (base height : Word) (scratch : Nat)
    (pre : List StackWord) (second top : StackWord)
    (hh : height.toNat = pre.length + 2)
    (hfit : base.toNat + 32 * height.toNat < 2^32)
    (hsep : scratch + 64 ≤ base.toNat ∨ base.toNat + 32 * height.toNat ≤ scratch)
    (hmatch : StackMatch mem base.toNat ((pre ++ [second]) ++ [top])) :
    let r := pop2 mem base height scratch
    r.status = 0 ∧ r.height.toNat = pre.length ∧ StackMatch r.mem base.toNat pre ∧
      WordMatch r.mem scratch top ∧ WordMatch r.mem (scratch + 32) second ∧
      (∀ i, (i < scratch ∨ scratch + 64 ≤ i) → r.mem i = mem i) := by
  let first := popWord mem base height scratch
  have ⟨hs, hht, hstack, htop, hframe⟩ := popWord_copy mem base height scratch (pre ++ [second]) top
    (by simpa [Nat.add_assoc] using hh) hfit (by omega) hmatch
  change first.status = 0 at hs
  change first.height.toNat = (pre ++ [second]).length at hht
  simp only [List.length_append, List.length_singleton] at hht
  have ⟨hs₂, hh₂, hstack₂, hsecond, hframe₂⟩ := popWord_copy first.mem base first.height (scratch + 32) pre second
    hht (by omega) (by omega) hstack
  have he : pop2 mem base height scratch = popWord first.mem base first.height (scratch + 32) := by
    unfold pop2
    change (if first.status = 0 then _ else first) = _
    rw [ite_eq_left hs]
  simp only [he]
  refine ⟨hs₂, hh₂, hstack₂, ?_, hsecond, ?_⟩
  · intro j
    have hj := j.isLt
    rw [hframe₂ _ (by omega)]
    exact htop j
  · intro i hi
    exact (hframe₂ i (by omega)).trans (hframe i (by omega))

/-- An empty stack leaves memory untouched and stops after the first pop. -/
theorem pop2_empty (mem : Memory) (base : Word) (scratch : Nat) :
    pop2 mem base 0 scratch = ⟨3, 0, mem⟩ := by
  rfl

/-- A singleton copies its only word before the second pop underflows. -/
theorem pop2_singleton (mem : Memory) (base : Word) (scratch : Nat) :
    pop2 mem base 1 scratch = ⟨3, 0, copy mem scratch base.toNat 32⟩ := by
  have hfirst : popWord mem base 1 scratch = ⟨0, 0, copy mem scratch base.toNat 32⟩ := by
    unfold popWord
    rw [ite_eq_right (show (1 : Word) ≠ 0 by decide)]
    have hslot : slotAddress base (1 - 1) = base := by
      unfold slotAddress
      rw [show (1 - 1 : Word) <<< 5 = 0#32 by decide, BitVec.add_zero]
    dsimp only
    rw [hslot]
    rfl
  unfold pop2
  rw [hfirst]
  change popWord (copy mem scratch base.toNat 32) base 0 (scratch + 32) = _
  rfl

/-- The pop copies only write their destination slots, including on underflow. -/
theorem pop2_outside (mem : Memory) (base height : Word) (scratch i : Nat)
    (hout : i < scratch ∨ scratch + 64 ≤ i) : (pop2 mem base height scratch).mem i = mem i := by
  have one (m : Memory) (h : Word) (dst : Nat) (hd : i < dst ∨ dst + 32 ≤ i) :
      (popWord m base h dst).mem i = m i := by
    unfold popWord
    split
    · rfl
    · exact ThumbByteLoop.copy_outside m dst _ 32 i hd
  unfold pop2
  dsimp only
  split
  · rw [one _ _ _ (by omega), one _ _ _ (by omega)]
  · exact one _ _ _ (by omega)

/-- Successful `pop_word` stores the new frame height before copying. -/
def popWordStore (mem : Memory) (base height : Word) (heightAddr dst : Nat) : Outcome :=
  if height = 0 then ⟨3, height, mem⟩ else
    let height' := height - 1
    ⟨0, height', copy (ThumbMemory.storeWord mem heightAddr height') dst
      (slotAddress base height').toNat 32⟩

def pop2Store (mem : Memory) (base height : Word) (heightAddr scratch : Nat) : Outcome :=
  let first := popWordStore mem base height heightAddr scratch
  if first.status = 0 then popWordStore first.mem base first.height heightAddr (scratch + 32)
  else first

/-- The frame word must be disjoint from both actual operand slots and from
scratch. The copy must also have disjoint source and destination ranges. -/
def PopStoreLayout (base height : Word) (heightAddr dst : Nat) : Prop :=
  let src := (slotAddress base (height - 1)).toNat
  (dst + 32 ≤ src ∨ src + 32 ≤ dst) ∧
    (heightAddr + 4 ≤ dst ∨ dst + 32 ≤ heightAddr) ∧
    (heightAddr + 4 ≤ src ∨ src + 32 ≤ heightAddr)

private theorem popWordStore_nonempty (mem : Memory) (base height : Word) (addr dst : Nat)
    (hn : height ≠ 0) (h : PopStoreLayout base height addr dst) :
    popWordStore mem base height addr dst =
      ⟨0, height - 1, ThumbMemory.storeWord (popWord mem base height dst).mem addr (height - 1)⟩ := by
  obtain ⟨hc, hd, hs⟩ := h
  simp only [popWordStore, popWord, ite_eq_right hn]
  rw [ThumbMemory.copy_storeWord _ _ _ _ _ _ hc hd hs]

/-- Moving the frame stores past their disjoint copies gives the original
operand-copy outcome with just its final height committed to memory. For
an empty stack there is no store; for a singleton there is only one. -/
theorem pop2Store_eq (mem : Memory) (base height : Word) (addr scratch : Nat)
    (hfirst : height ≠ 0 → PopStoreLayout base height addr scratch)
    (hsecond : height - 1 ≠ 0 → PopStoreLayout base (height - 1) addr (scratch + 32)) :
    pop2Store mem base height addr scratch =
      let p := pop2 mem base height scratch
      if height = 0 then p else {p with mem := ThumbMemory.storeWord p.mem addr p.height} := by
  by_cases hz : height = 0
  · subst height
    rfl
  · let first := popWord mem base height scratch
    have hplain : first = ⟨0, height - 1, copy mem scratch (slotAddress base (height - 1)).toNat 32⟩ := by
      unfold first popWord
      rw [ite_eq_right hz]
    have hst := popWordStore_nonempty mem base height addr scratch hz (hfirst hz)
    have hsecondPlain : pop2 mem base height scratch =
        popWord first.mem base (height - 1) (scratch + 32) := by
      unfold pop2
      change (if first.status = 0 then popWord first.mem base first.height (scratch + 32) else first) = _
      rw [hplain]
      rfl
    unfold pop2Store
    rw [hst, ite_eq_right hz, hsecondPlain]
    let before := first.mem
    let h := height - 1
    change popWordStore (ThumbMemory.storeWord before addr h) base h addr (scratch + 32) =
      {popWord before base h (scratch + 32) with
        mem := ThumbMemory.storeWord (popWord before base h (scratch + 32)).mem addr
          (popWord before base h (scratch + 32)).height}
    by_cases he : h = 0
    · simp only [popWordStore, popWord, ite_eq_left he]
    · have ⟨hc, hd, hs⟩ := hsecond he
      simp only [popWordStore, popWord, ite_eq_right he]
      rw [ThumbMemory.storeWord_overwrite, ThumbMemory.copy_storeWord _ _ _ _ _ _ hc hd hs]

/-- Reading the height word after `pop2` gives the projected height, even
when the second pop underflows. No write takes place on an empty stack. -/
theorem pop2Store_height (mem : Memory) (base height addr : Word) (scratch : Nat)
    (readable : Word → Bool) (ha : ThumbReturn.aligned addr) (hr : readable addr = true)
    (hentry : ThumbMemory.wordView mem readable addr = some height)
    (hfirst : height ≠ 0 → PopStoreLayout base height addr.toNat scratch)
    (hsecond : height - 1 ≠ 0 → PopStoreLayout base (height - 1) addr.toNat (scratch + 32)) :
    let r := pop2Store mem base height addr.toNat scratch
    ThumbMemory.wordView r.mem readable addr = some r.height := by
  dsimp only
  rw [pop2Store_eq _ _ _ _ _ hfirst hsecond]
  by_cases hz : height = 0
  · subst height
    exact hentry
  · rw [ite_eq_right hz]
    change ThumbMemory.wordView
      (ThumbMemory.storeWord (pop2 mem base height scratch).mem addr.toNat
        (pop2 mem base height scratch).height) readable addr = _
    rw [ThumbMemory.wordView_storeWord _ _ _ _ ha hr]
    simp [ThumbReturn.writeWord]

/-- Read the height, store the decremented word, then read the stack base.
An empty stack returns before the store and base load. -/
def popWordFromFrame (mem : Memory) (readable : Word → Bool) (frame dst : Word) : Option Outcome := do
  let height ← ThumbMemory.wordView mem readable (frame + 36)
  if height = 0 then pure ⟨3, height, mem⟩ else
    let height' := height - 1
    let after := ThumbMemory.storeWord mem (frame + 36).toNat height'
    let base ← ThumbMemory.wordView after readable (frame + 28)
    pure ⟨0, height', copy after dst.toNat (slotAddress base height').toNat 32⟩

/-- Read the scratch pointer again from the first pop's memory before the
second call. This projects out the helper prologues and epilogues. -/
def pop2FromFrame (mem : Memory) (readable : Word → Bool) (frame : Word) : Option Outcome := do
  let scratch ← ThumbMemory.wordView mem readable (frame + 48)
  let first ← popWordFromFrame mem readable frame scratch
  if first.status = 0 then
    let scratch' ← ThumbMemory.wordView first.mem readable (frame + 48)
    popWordFromFrame first.mem readable frame (scratch' + 32)
  else pure first

theorem popWordFromFrame_empty (mem : Memory) (readable : Word → Bool) (frame dst : Word)
    (hh : ThumbMemory.wordView mem readable (frame + 36) = some 0) :
    popWordFromFrame mem readable frame dst = some ⟨3, 0, mem⟩ := by
  unfold popWordFromFrame
  rw [hh]
  rfl

theorem popWordFromFrame_eq (mem : Memory) (readable : Word → Bool) (frame dst base height : Word)
    (hh : ThumbMemory.wordView mem readable (frame + 36) = some height)
    (hb : height ≠ 0 → ThumbMemory.wordView mem readable (frame + 28) = some base)
    (ha : ThumbReturn.aligned (frame + 36)) (hr : readable (frame + 36) = true) :
    popWordFromFrame mem readable frame dst = some (popWordStore mem base height (frame + 36).toNat dst.toNat) := by
  by_cases he : height = 0
  · subst height
    exact popWordFromFrame_empty mem readable frame dst hh
  · have hne : frame + (28 : Word) ≠ frame + 36 := by
      rw [ne_eq, BitVec.add_right_inj]
      decide
    unfold popWordFromFrame
    rw [hh]
    change (if height = 0 then _ else _) = _
    rw [ite_eq_right he]
    dsimp only
    rw [ThumbMemory.wordView_storeWord _ _ _ _ ha hr]
    have hbase := hb he
    simp only [ThumbReturn.writeWord, ite_eq_right hne, hbase, popWordStore, ite_eq_right he]
    rfl

private theorem wordView_after_copy (mem : Memory) (readable : Word → Bool) (dst src : Nat) (addr : Word)
    (hout : addr.toNat + 4 ≤ dst ∨ dst + 32 ≤ addr.toNat) :
    ThumbMemory.wordView (copy mem dst src 32) readable addr = ThumbMemory.wordView mem readable addr := by
  apply ThumbMemory.wordView_congr
  intro i hi
  exact ThumbByteLoop.copy_outside _ _ _ _ _ (by omega)

/-- The frame-backed projection agrees with the value-backed model when the
first copy does not overwrite any of the three words reloaded for the second
pop. On an empty stack, neither path needs a base read. -/
theorem pop2FromFrame_eq (mem : Memory) (readable : Word → Bool) (frame base height scratch : Word)
    (hh : ThumbMemory.wordView mem readable (frame + 36) = some height)
    (hb : height ≠ 0 → ThumbMemory.wordView mem readable (frame + 28) = some base)
    (hs : ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (ha : ThumbReturn.aligned (frame + 36)) (hr : readable (frame + 36) = true)
    (hfit : scratch.toNat + 32 < 2^32)
    (hsep : ∀ addr ∈ [frame + 28, frame + 36, frame + 48],
      addr.toNat + 4 ≤ scratch.toNat ∨ scratch.toNat + 32 ≤ addr.toNat) :
    pop2FromFrame mem readable frame = some (pop2Store mem base height (frame + 36).toNat scratch.toNat) := by
  unfold pop2FromFrame
  rw [hs]
  change (do
    let first ← popWordFromFrame mem readable frame scratch
    _) = _
  rw [popWordFromFrame_eq _ _ _ _ base height hh hb ha hr]
  by_cases he : height = 0
  · subst height
    rfl
  let haddr := frame + 36
  let saved := ThumbMemory.storeWord mem haddr.toNat (height - 1)
  let after := copy saved scratch.toNat (slotAddress base (height - 1)).toNat 32
  have keep (addr : Word) (hm : addr ∈ [frame + 28, frame + 36, frame + 48]) :
      ThumbMemory.wordView after readable addr =
        ThumbReturn.writeWord (ThumbMemory.wordView mem readable) haddr (height - 1) addr := by
    rw [wordView_after_copy _ _ _ _ _ (hsep addr hm)]
    rw [ThumbMemory.wordView_storeWord _ _ _ _ ha hr]
  have hbase : ThumbMemory.wordView after readable (frame + 28) = some base := by
    rw [keep _ (by simp)]
    have hne : frame + (28 : Word) ≠ haddr := by
      dsimp only [haddr]
      rw [ne_eq, BitVec.add_right_inj]
      decide
    exact (ite_eq_right hne).trans (hb he)
  have hheight : ThumbMemory.wordView after readable haddr = some (height - 1) := by
    rw [keep _ (by simp [haddr])]
    simp [ThumbReturn.writeWord]
  have hScratch : ThumbMemory.wordView after readable (frame + 48) = some scratch := by
    rw [keep _ (by simp)]
    have hne : frame + (48 : Word) ≠ haddr := by
      dsimp only [haddr]
      rw [ne_eq, BitVec.add_right_inj]
      decide
    exact (ite_eq_right hne).trans hs
  unfold pop2Store
  rw [show popWordStore mem base height (frame + 36).toNat scratch.toNat = ⟨0, height - 1, after⟩ by
    unfold popWordStore
    rw [ite_eq_right he]]
  change (do
    let scratch' ← ThumbMemory.wordView after readable (frame + 48)
    popWordFromFrame after readable frame (scratch' + 32)) =
    some (popWordStore after base (height - 1) haddr.toNat (scratch.toNat + 32))
  rw [hScratch]
  change popWordFromFrame after readable frame (scratch + 32) = _
  rw [popWordFromFrame_eq _ _ _ _ base (height - 1) hheight (fun _ => hbase) ha hr]
  have haddr' : (scratch + 32).toNat = scratch.toNat + 32 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt hfit
  rw [haddr']

/-- The two pops only write the operand copies and the frame height. -/
theorem pop2Store_outside (mem : Memory) (base height : Word) (heightAddr scratch addr : Nat)
    (hfirst : height ≠ 0 → PopStoreLayout base height heightAddr scratch)
    (hsecond : height - 1 ≠ 0 → PopStoreLayout base (height - 1) heightAddr (scratch + 32))
    (hs : addr < scratch ∨ scratch + 64 ≤ addr)
    (hh : addr < heightAddr ∨ heightAddr + 4 ≤ addr) :
    (pop2Store mem base height heightAddr scratch).mem addr = mem addr := by
  have hpop := pop2_outside mem base height scratch addr hs
  rw [pop2Store_eq _ _ _ _ _ hfirst hsecond]
  split
  · exact hpop
  · exact (ThumbMemory.storeWord_outside _ _ _ _ hh).trans hpop

/-- The pops preserve a word read disjoint from the height and operand writes. -/
theorem pop2Store_preserves_word (mem : Memory) (base height : Word) (heightAddr scratch : Nat)
    (readable : Word → Bool) (addr : Word)
    (hfirst : height ≠ 0 → PopStoreLayout base height heightAddr scratch)
    (hsecond : height - 1 ≠ 0 → PopStoreLayout base (height - 1) heightAddr (scratch + 32))
    (hs : addr.toNat + 4 ≤ scratch ∨ scratch + 64 ≤ addr.toNat)
    (hh : addr.toNat + 4 ≤ heightAddr ∨ heightAddr + 4 ≤ addr.toNat) :
    ThumbMemory.wordView (pop2Store mem base height heightAddr scratch).mem readable addr =
      ThumbMemory.wordView mem readable addr := by
  apply ThumbMemory.wordView_congr
  intro i hi
  exact pop2Store_outside mem base height heightAddr scratch (addr.toNat + i) hfirst hsecond
    (by omega) (by omega)

/-- The height store does not alter the two copied operands. -/
theorem pop2Store_operands (mem : Memory) (base height : Word) (heightAddr scratch : Nat)
    (pre : List StackWord) (cond dest : StackWord)
    (hh : height.toNat = pre.length + 2)
    (hfit : base.toNat + 32 * height.toNat < 2^32)
    (hsep : scratch + 64 ≤ base.toNat ∨ base.toNat + 32 * height.toNat ≤ scratch)
    (hheight : heightAddr + 4 ≤ scratch ∨ scratch + 64 ≤ heightAddr)
    (hmatch : StackMatch mem base.toNat ((pre ++ [cond]) ++ [dest]))
    (hfirst : height ≠ 0 → PopStoreLayout base height heightAddr scratch)
    (hsecond : height - 1 ≠ 0 → PopStoreLayout base (height - 1) heightAddr (scratch + 32)) :
    let r := pop2Store mem base height heightAddr scratch
    r.status = 0 ∧ r.height.toNat = pre.length ∧
      WordMatch r.mem scratch dest ∧ WordMatch r.mem (scratch + 32) cond := by
  obtain ⟨hs, hn, _, hd, hc, _⟩ := pop2_success mem base height scratch pre cond dest hh hfit hsep hmatch
  have hz : height ≠ 0 := by
    intro he
    rw [he] at hh
    change 0 = pre.length + 2 at hh
    omega
  dsimp only
  rw [pop2Store_eq _ _ _ _ _ hfirst hsecond, ite_eq_right hz]
  refine ⟨hs, hn, ?_, ?_⟩
  · intro j
    have hj := j.isLt
    dsimp only
    rw [ThumbMemory.storeWord_outside _ _ _ _ (by omega)]
    exact hd j
  · intro j
    have hj := j.isLt
    dsimp only
    rw [ThumbMemory.storeWord_outside _ _ _ _ (by omega)]
    exact hc j

/-- For a short stack the second pop is never successful. The empty path
writes nothing; the singleton copies one word and stores height zero. -/
theorem pop2FromFrame_short (mem : Memory) (readable : Word → Bool)
    (frame base height scratch : Word)
    (hh : ThumbMemory.wordView mem readable (frame + 36) = some height)
    (hb : height ≠ 0 → ThumbMemory.wordView mem readable (frame + 28) = some base)
    (hs : ThumbMemory.wordView mem readable (frame + 48) = some scratch)
    (ha : ThumbReturn.aligned (frame + 36)) (hr : readable (frame + 36) = true)
    (hfit : scratch.toNat + 32 < 2^32)
    (hsep : ∀ a ∈ [frame + 28, frame + 36, frame + 48],
      a.toNat + 4 ≤ scratch.toNat ∨ scratch.toNat + 32 ≤ a.toNat)
    (hfirst : height ≠ 0 → PopStoreLayout base height (frame + 36).toNat scratch.toNat)
    (hshort : height.toNat < 2) :
    pop2FromFrame mem readable frame = some ⟨3, 0,
      if height = 0 then mem else ThumbMemory.storeWord
        (copy mem scratch.toNat base.toNat 32) (frame + 36).toNat 0⟩ := by
  have casesHeight : height = 0 ∨ height = 1 := by
    have h : height.toNat = 0 ∨ height.toNat = 1 := by omega
    exact h.imp (fun he => BitVec.eq_of_toNat_eq he) (fun he => BitVec.eq_of_toNat_eq he)
  rw [pop2FromFrame_eq mem readable frame base height scratch hh hb hs ha hr hfit hsep]
  rcases casesHeight with rfl | rfl
  · rfl
  · have hsecond : (1 : Word) - 1 ≠ 0 →
        PopStoreLayout base (1 - 1) (frame + 36).toNat (scratch.toNat + 32) :=
      fun hn => (hn (by decide)).elim
    rw [pop2Store_eq _ _ _ _ _ hfirst hsecond, pop2_singleton,
      ite_eq_right (show (1 : Word) ≠ 0 by decide)]
    rfl

end PicoEvm.ThumbPop
