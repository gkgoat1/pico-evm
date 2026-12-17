module

public import EvmRef.Verification.ThumbPush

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

end PicoEvm.ThumbPop
