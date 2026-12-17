module

public import EvmRef.Verification.ThumbAdd
public import EvmRef.Verification.ThumbPop

@[expose] public section

namespace PicoEvm.ThumbAddMemory

open ThumbByteLoop (Memory store)

/-- Bytes in descending address order, as visited by the ADD helper. -/
def readRev (mem : Memory) (base : Nat) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => mem (base + n) :: readRev mem base n

/-- Successful byte-access projection of the helper before its return. -/
def run (mem : Memory) (dst a b : Nat) : Nat → Nat → Memory × Nat
  | 0, c => (mem, c)
  | n + 1, c =>
    let d := ThumbAdd.digit (mem (a + n)) (mem (b + n)) c
    run (store mem (dst + n) d.1) dst a b n d.2

/-- A descending store must not change any operand byte still to be read. -/
def Safe (dst src n : Nat) : Prop :=
  ∀ j k : Nat, j < k → k < n → dst + k ≠ src + j

theorem Safe.exact (base n : Nat) : Safe base base n := by
  intro j k hj _ he
  omega

theorem Safe.disjoint (dst src n : Nat) (h : dst + n ≤ src ∨ src + n ≤ dst) : Safe dst src n := by
  intro j k hj hk he
  omega

private theorem readRev_congr (mem other : Memory) (base n : Nat)
    (h : ∀ j < n, mem (base + j) = other (base + j)) :
    readRev mem base n = readRev other base n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readRev, readRev, h n (by omega), ih (fun j hj => h j (by omega))]

/-- The body writes only destination bytes, regardless of operand aliasing. -/
theorem run_outside (mem : Memory) (dst a b n c q : Nat)
    (h : q < dst ∨ dst + n ≤ q) : (run mem dst a b n c).1 q = mem q := by
  induction n generalizing mem c with
  | zero => rfl
  | succ n ih =>
    rw [run, ih _ _ (by omega)]
    exact ite_eq_right (by omega)

/-- The descending memory loop computes the arithmetic result on the entry
operands and leaves the final carry in the modeled return value. -/
theorem run_correct (mem : Memory) (dst a b n c : Nat)
    (ha : Safe dst a n) (hb : Safe dst b n) :
    let out := run mem dst a b n c
    let model := ThumbAdd.addDigits ((readRev mem a n).zip (readRev mem b n)) c
    readRev out.1 dst n = model.1 ∧ out.2 = model.2 := by
  induction n generalizing mem c with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    let d := ThumbAdd.digit (mem (a + n)) (mem (b + n)) c
    let next := store mem (dst + n) d.1
    have keep (src : Nat) (hs : Safe dst src (n + 1)) :
        readRev next src n = readRev mem src n := by
      apply readRev_congr
      intro j hj
      exact ite_eq_right (Ne.symm (hs j n hj (by omega)))
    obtain ⟨hout, hc⟩ := ih next d.2
      (fun j k hj hk => ha j k hj (by omega)) (fun j k hj hk => hb j k hj (by omega))
    rw [keep a ha, keep b hb] at hout hc
    have htop : (run next dst a b n d.2).1 (dst + n) = d.1 :=
      (run_outside next dst a b n d.2 (dst + n) (Or.inr (Nat.le_refl _))).trans
        (ite_eq_left rfl)
    change readRev (run next dst a b n d.2).1 dst (n + 1) = _ ∧ _
    simp only [readRev, List.zip_cons_cons, ThumbAdd.addDigits]
    exact ⟨by rw [htop, hout], hc⟩

private theorem readRev_take (mem : Memory) (base : Nat) (w : ThumbPop.StackWord)
    (h : ThumbPop.WordMatch mem base w) (n : Nat) (hn : n ≤ 32) :
    readRev mem base n = ((AddReference.bytes w).take n).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hidx : n < (AddReference.bytes w).length := by
      simp [AddReference.bytes]; omega
    rw [readRev, List.take_succ_eq_append_getElem hidx, List.reverse_append, ih (by omega)]
    simp only [List.reverse_singleton, List.singleton_append]
    have hbyte := h ⟨n, by omega⟩
    have hindex : (AddReference.bytes w)[n] = (w.val[n]'(by simpa [AddReference.bytes] using hidx)).bv :=
      List.getElem_map Aeneas.Std.U8.bv
    rw [hindex, hbyte]

private theorem readRev_injective_at (mem other : Memory) (base n : Nat)
    (h : readRev mem base n = readRev other base n) :
    ∀ j < n, mem (base + j) = other (base + j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [readRev, List.cons.injEq] at h
    intro j hj
    by_cases he : j = n
    · simpa only [he] using h.1
    · exact ih h.2 j (by omega)

private theorem wordMatch_of_readRev (mem : Memory) (base : Nat) (w : ThumbPop.StackWord)
    (h : readRev mem base 32 = (AddReference.bytes w).reverse) :
    ThumbPop.WordMatch mem base w := by
  let other : Memory := fun i => (w.val[i - base]?.getD 0#u8).bv
  have ho : ThumbPop.WordMatch other base w := by
    intro j
    simp only [other, Nat.add_sub_cancel_left]
    rw [List.getElem?_eq_getElem (by simp), Option.getD_some]
  have he := readRev_take other base w ho 32 (by decide)
  have hlen : (AddReference.bytes w).length = 32 := by simp [AddReference.bytes]
  rw [List.take_of_length_le (by omega)] at he
  intro j
  exact (readRev_injective_at mem other base 32 (h.trans he.symm) j.val j.isLt).trans (ho j)

/-- The projected helper writes the extracted Rust word, even when the
  destination is exactly one of the source addresses. -/
theorem run_agrees (mem : Memory) (dst a b : Nat) (x y : ThumbPop.StackWord)
    (ha : Safe dst a 32) (hb : Safe dst b 32)
    (hx : ThumbPop.WordMatch mem a x) (hy : ThumbPop.WordMatch mem b y) :
    ∃ out, evm_ref.wrapping_add x y = Aeneas.Std.RustM.ok out ∧
      ThumbPop.WordMatch (run mem dst a b 32 0).1 dst out := by
  obtain ⟨out, hr, hbytes⟩ := AddReference.wrapping_add_agrees x y
  have he := (run_correct mem dst a b 32 0 ha hb).1
  rw [readRev_take mem a x hx 32 (by decide), readRev_take mem b y hy 32 (by decide)] at he
  exact ⟨out, hr, wordMatch_of_readRev _ _ _ (he.trans hbytes.symm)⟩

end PicoEvm.ThumbAddMemory
