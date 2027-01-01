module

public import EvmRef.Verification.ThumbByteLoop

@[expose] public section

namespace PicoEvm.ThumbMemory

open ThumbByteLoop (Memory store)
open ThumbReturn (Word aligned writeWord)

/-- Load four bytes in little-endian order. Access checks belong to `wordView`. -/
def load (mem : Memory) (addr : Nat) : Word :=
  mem (addr + 3) ++ mem (addr + 2) ++ mem (addr + 1) ++ mem addr

/-- View byte memory as the readable aligned words used by the Thumb tails.
The caller supplies the readable region; this does not create permissions. -/
def wordView (mem : Memory) (readable : Word → Bool) : ThumbReturn.Memory :=
  fun addr => if aligned addr ∧ readable addr = true then some (load mem addr.toNat) else none

/-- The four writes of an aligned little-endian word store. The caller
supplies permission and a non-wrapping address. -/
def storeWord (mem : Memory) (addr : Nat) (value : Word) : Memory :=
  store (store (store (store mem addr (value.extractLsb' 0 8))
    (addr + 1) (value.extractLsb' 8 8)) (addr + 2) (value.extractLsb' 16 8))
    (addr + 3) (value.extractLsb' 24 8)

/-- A word store changes exactly its four byte positions. -/
theorem storeWord_at (mem : Memory) (addr : Nat) (v : Word) (i : Nat) :
    storeWord mem addr v i = if i = addr + 3 then v.extractLsb' 24 8 else
      if i = addr + 2 then v.extractLsb' 16 8 else
      if i = addr + 1 then v.extractLsb' 8 8 else
      if i = addr then v.extractLsb' 0 8 else mem i := rfl

theorem storeWord_outside (mem : Memory) (addr : Nat) (v : Word) (i : Nat)
    (h : i < addr ∨ addr + 4 ≤ i) : storeWord mem addr v i = mem i := by
  rw [storeWord_at, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]

theorem storeWord_overwrite (mem : Memory) (addr : Nat) (v w : Word) :
    storeWord (storeWord mem addr v) addr w = storeWord mem addr w := by
  funext i
  simp only [storeWord_at]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split <;> rfl

/-- A height store disjoint from both copy ranges can be moved after the copy. -/
theorem copy_storeWord (mem : Memory) (dst src n addr : Nat) (v : Word)
    (hcopy : dst + n ≤ src ∨ src + n ≤ dst)
    (hdst : addr + 4 ≤ dst ∨ dst + n ≤ addr)
    (hsrc : addr + 4 ≤ src ∨ src + n ≤ addr) :
    ThumbByteLoop.copy (storeWord mem addr v) dst src n =
      storeWord (ThumbByteLoop.copy mem dst src n) addr v := by
  funext i
  rw [ThumbByteLoop.copy_at _ _ _ _ _ hcopy]
  by_cases hi : dst ≤ i ∧ i < dst + n
  · rw [ite_eq_left hi, storeWord_outside _ _ _ _ (by omega),
      storeWord_outside _ _ _ _ (by omega), ThumbByteLoop.copy_at _ _ _ _ _ hcopy, ite_eq_left hi]
  · rw [ite_eq_right hi]
    simp only [storeWord_at, ThumbByteLoop.copy_at _ _ _ _ _ hcopy, hi, ite_false]

/-- Reading an aligned word only observes its four bytes. -/
theorem wordView_congr (before after : Memory) (readable : Word → Bool) (addr : Word)
    (h : ∀ i < 4, after (addr.toNat + i) = before (addr.toNat + i)) :
    wordView after readable addr = wordView before readable addr := by
  have h0 : after addr.toNat = before addr.toNat := h 0 (by decide)
  simp only [wordView, load, h 3 (by decide), h 2 (by decide), h 1 (by decide), h0]

/-- A word store does not disturb a load from a disjoint aligned address. -/
theorem load_storeWord_outside (mem : Memory) (addr : Nat) (v : Word) (q : Nat)
    (h : q + 4 ≤ addr ∨ addr + 4 ≤ q) :
    load (storeWord mem addr v) q = load mem q := by
  unfold load
  rw [storeWord_outside _ _ _ _ (by omega : q + 3 < addr ∨ addr + 4 ≤ q + 3),
    storeWord_outside _ _ _ _ (by omega : q + 2 < addr ∨ addr + 4 ≤ q + 2),
    storeWord_outside _ _ _ _ (by omega : q + 1 < addr ∨ addr + 4 ≤ q + 1),
    storeWord_outside _ _ _ _ (by omega : q < addr ∨ addr + 4 ≤ q)]

/-- A little-endian load recovers the word written at the same address. -/
theorem load_store_same (mem : Memory) (addr : Nat) (v : Word) :
    load (storeWord mem addr v) addr = v := by
  unfold load storeWord store
  simp only [ite_true, ite_eq_right (show addr + 2 ≠ addr + 3 by omega),
    ite_eq_right (show addr + 1 ≠ addr + 3 by omega), ite_eq_right (show addr + 1 ≠ addr + 2 by omega),
    ite_eq_right (show addr ≠ addr + 3 by omega), ite_eq_right (show addr ≠ addr + 2 by omega),
    ite_eq_right (show addr ≠ addr + 1 by omega)]
  have e24 : v.extractLsb' 24 8 ++ v.extractLsb' 16 8 = v.extractLsb' 16 16 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    split <;> rename_i h
    · simp only [h, decide_true, Bool.true_and]
    · rw [show 24 + (i - 8) = 16 + i by omega]
      simp only [show i - 8 < 8 by omega, decide_true, Bool.true_and]
  rw [e24]
  have e16 : v.extractLsb' 16 16 ++ v.extractLsb' 8 8 = v.extractLsb' 8 24 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    split <;> rename_i h
    · simp only [h, decide_true, Bool.true_and]
    · rw [show 16 + (i - 8) = 8 + i by omega]
      simp only [show i - 8 < 16 by omega, decide_true, Bool.true_and]
  rw [e16]
  exact BitVec.extractLsb'_append_extractLsb'

/-- The store is invisible to reads of any other aligned word. The existing
word model therefore observes precisely its one-cell update. -/
theorem wordView_storeWord (mem : Memory) (readable : Word → Bool) (addr value : Word)
    (ha : aligned addr) (hr : readable addr = true) :
    wordView (storeWord mem addr.toNat value) readable = writeWord (wordView mem readable) addr value := by
  funext q
  by_cases he : q = addr
  · subst q
    unfold wordView
    erw [ite_eq_left ⟨ha, hr⟩]
    rw [load_store_same]
    simp [writeWord]
  · rw [show writeWord (wordView mem readable) addr value q = wordView mem readable q from
      ite_eq_right he]
    by_cases hq : aligned q
    · apply wordView_congr
      intro i hi
      have hn : q.toNat ≠ addr.toNat := fun e => he (BitVec.eq_of_toNat_eq e)
      change q.toNat % 4 = 0 at hq
      change addr.toNat % 4 = 0 at ha
      simp only [storeWord, store, ite_eq_right (show q.toNat + i ≠ addr.toNat + 3 by omega),
        ite_eq_right (show q.toNat + i ≠ addr.toNat + 2 by omega),
        ite_eq_right (show q.toNat + i ≠ addr.toNat + 1 by omega),
        ite_eq_right (show q.toNat + i ≠ addr.toNat by omega)]
    · unfold wordView
      have hn : ¬(aligned q ∧ readable q = true) := fun h => hq h.1
      rw [ite_eq_right hn, ite_eq_right hn]

/-- Write consecutive little-endian words at four-byte stride. The caller
supplies the writable region and ensures it does not wrap. -/
def storeWords (mem : Memory) (base : Nat) : List Word → Memory
  | [] => mem
  | w :: ws => storeWords (storeWord mem base w) (base + 4) ws

theorem storeWords_outside (mem : Memory) (base : Nat) (ws : List Word) (addr : Nat)
    (h : addr < base ∨ base + 4 * ws.length ≤ addr) : storeWords mem base ws addr = mem addr := by
  induction ws generalizing mem base with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.length_cons] at h
    rw [storeWords, ih _ _ (by omega), storeWord_outside _ _ _ _ (by omega)]

theorem load_storeWords (mem : Memory) (base : Nat) (ws : List Word) (i : Nat) (w : Word)
    (h : ws[i]? = some w) : load (storeWords mem base ws) (base + 4 * i) = w := by
  induction ws generalizing mem base i with
  | nil => simp at h
  | cons v ws ih =>
    cases i with
    | zero =>
      have hv : v = w := Option.some.inj h
      subst w
      simp only [Nat.mul_zero, Nat.add_zero, storeWords, load]
      rw [storeWords_outside _ _ _ (base + 3) (Or.inl (by omega)),
        storeWords_outside _ _ _ (base + 2) (Or.inl (by omega)),
        storeWords_outside _ _ _ (base + 1) (Or.inl (by omega)),
        storeWords_outside _ _ _ base (Or.inl (by omega))]
      exact load_store_same mem base v
    | succ i =>
      rw [storeWords, show base + 4 * (i + 1) = base + 4 + 4 * i by omega]
      exact ih _ _ _ h

/-- A readable word view exposes the little-endian byte load. -/
theorem load_of_wordView (mem : Memory) (readable : Word → Bool) (addr : Word) (v : Word)
    (h : wordView mem readable addr = some v) : load mem addr.toNat = v := by
  simp only [wordView] at h
  split at h
  · exact Option.some.inj h
  · exact absurd h (by simp)

example : wordView (fun i => if i = 0 then 0x78 else if i = 1 then 0x56
    else if i = 2 then 0x34 else 0x12) (fun _ => true) 0 = some 0x12345678 := by
  decide

end PicoEvm.ThumbMemory
