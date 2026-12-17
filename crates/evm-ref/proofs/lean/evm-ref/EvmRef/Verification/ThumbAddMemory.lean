module

public import EvmRef.Verification.ThumbAdd
public import EvmRef.Verification.ThumbByteLoop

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

end PicoEvm.ThumbAddMemory
