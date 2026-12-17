module

public import EvmRef.Verification.ThumbByteLoop
public import EvmRef.Verification.StopRefinement

@[expose] public section

open Aeneas.Std

namespace PicoEvm.ThumbJump

/-- The `evm_u256_iszero` loop returns 1 on exhaustion and 0 at the first
nonzero byte. The caller supplies successful loads from a non-wrapping range. -/
def iszero (mem : ThumbByteLoop.Memory) (addr : Nat) : Nat → BitVec 32
  | 0 => 1
  | n + 1 => if mem addr = 0 then iszero mem (addr + 1) n else 0

private theorem iszero_list (mem : ThumbByteLoop.Memory) (addr : Nat) (bs : List U8)
    (hmem : ∀ i (hi : i < bs.length), mem (addr + i) = bs[i].bv) :
    iszero mem addr bs.length = if bs.any (fun b => b != 0#u8) then 0 else 1 := by
  induction bs generalizing addr with
  | nil => rfl
  | cons b bs ih =>
    have hb : mem addr = b.bv := hmem 0 (by simp)
    have ht : ∀ i (hi : i < bs.length), mem (addr + 1 + i) = bs[i].bv := by
      intro i hi
      rw [show addr + 1 + i = addr + (i + 1) by omega]
      exact hmem (i + 1) (Nat.succ_lt_succ hi)
    by_cases hz : b = 0#u8
    · subst b
      simp only [List.length_cons, iszero, hb, List.any_cons, bne_self_eq_false,
        Bool.false_or, ite_eq_left (show (0#u8).bv = 0 from rfl)]
      exact ih (addr + 1) ht
    · have hne : b.bv ≠ 0 := fun h => hz (U8.bv_eq_imp_eq _ _ h)
      rw [List.length_cons, iszero, hb, ite_eq_right hne]
      simp [List.any_cons, bne_iff_ne.mpr hz]

/-- At the JUMPI call site, the helper's return is zero exactly when the
extracted Rust condition calls for checking the destination. -/
theorem condition_agrees (mem : ThumbByteLoop.Memory) (addr : Nat) (cond : AddReference.WordBytes)
    (hmem : ∀ j : Fin 32, mem (addr + j.val) = (cond.val[j.val]'(by simp)).bv) :
    (iszero mem addr 32 == 0) = cond.val.any (fun b => b != 0#u8) := by
  have hlen : cond.val.length = 32 := cond.property
  have h := iszero_list mem addr cond.val (fun i hi => hmem ⟨i, by omega⟩)
  rw [hlen] at h
  rw [h]
  cases cond.val.any (fun b => b != 0#u8) <;> rfl

/-- Byte OR accumulation used by `evm_fit_u32` to check the upper bytes. -/
def orBytes (mem : ThumbByteLoop.Memory) (addr : Nat) (acc : BitVec 8) : Nat → BitVec 8
  | 0 => acc
  | n + 1 => orBytes mem (addr + 1) (acc ||| mem addr) n

private theorem orBytes_zero (mem : ThumbByteLoop.Memory) (addr : Nat) (bs : List U8)
    (hmem : ∀ i (hi : i < bs.length), mem (addr + i) = bs[i].bv) (acc : BitVec 8) :
    orBytes mem addr acc bs.length = 0 ↔
      acc = 0 ∧ bs.any (fun b => b != 0#u8) = false := by
  induction bs generalizing addr acc with
  | nil => simp [orBytes]
  | cons b bs ih =>
    have hb : mem addr = b.bv := hmem 0 (by simp)
    have ht : ∀ i (hi : i < bs.length), mem (addr + 1 + i) = bs[i].bv := by
      intro i hi
      rw [show addr + 1 + i = addr + (i + 1) by omega]
      exact hmem (i + 1) (Nat.succ_lt_succ hi)
    rw [List.length_cons, orBytes, ih _ ht, hb]
    erw [BitVec.or_eq_zero_iff]
    have hz : b.bv = 0 ↔ b = 0#u8 := ⟨U8.bv_eq_imp_eq _ _, fun h => h ▸ rfl⟩
    simp only [List.any_cons, Bool.or_eq_false_iff, bne_eq_false_iff_eq, ← and_assoc]
    exact and_congr (and_congr Iff.rfl hz) Iff.rfl

/-- The low-word assembly uses three shifts and three ORs. -/
def pack (a b c d : BitVec 8) : BitVec 32 :=
  (((a.zeroExtend 32 <<< 24) ||| (b.zeroExtend 32 <<< 16)) ||| (c.zeroExtend 32 <<< 8)) |||
    d.zeroExtend 32

private theorem pack_eq (a b c d : BitVec 8) :
    pack a b c d = BitVec.fromBEBytes [a, b, c, d] := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (pack a b c d).getLsbD i = (BitVec.fromLEBytes [d, c, b, a]).getLsbD i
  simp only [pack, BitVec.fromLEBytes.eq_2, BitVec.fromLEBytes.eq_1, List.length_cons,
    List.length_nil, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  simp only [show 8 * (0 + 1) = 8 by decide, show 8 * (0 + 1 + 1) = 16 by decide,
    show 8 * (0 + 1 + 1 + 1) = 24 by decide, show 8 * (0 + 1 + 1 + 1 + 1) = 32 by decide]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega, show i < 24 by omega, hi]
  · have hd := BitVec.getLsbD_of_ge d i (by omega)
    by_cases h16 : i < 16
    · simp [h8, h16, show i < 24 by omega, hi, show i - 8 < 8 by omega,
        show i - 8 < 24 by omega, show i - 8 < 32 by omega, hd]
    · have hc := BitVec.getLsbD_of_ge c (i - 8) (by omega)
      by_cases h24 : i < 24
      · simp [h8, h16, h24, hi, hd, hc, show i - 8 < 32 by omega,
          show i - 8 < 24 by omega, show ¬ i - 8 < 8 by omega,
          show i - 8 - 8 = i - 16 by omega, show i - 16 < 8 by omega,
          show i - 16 < 16 by omega, show i - 16 < 24 by omega, show i - 16 < 32 by omega]
      · have hb := BitVec.getLsbD_of_ge b (i - 16) (by omega)
        simp [h8, h16, h24, hi, hd, hc, hb, show i - 8 < 24 by omega,
          show i - 8 < 32 by omega, show ¬ i - 8 < 8 by omega,
          show i - 8 - 8 = i - 16 by omega, show i - 16 < 16 by omega,
          show i - 16 < 24 by omega, show i - 16 < 32 by omega, show ¬ i - 16 < 8 by omega,
          show i - 16 - 8 = i - 24 by omega, show i - 24 < 8 by omega,
          show i - 24 < 16 by omega, show i - 24 < 32 by omega]

/-- Project `evm_fit_u32` to its two returned values. The OR accumulation
can use eight bits because every byte load is zero-extended. -/
def fitU32 (mem : ThumbByteLoop.Memory) (addr : Nat) : Bool × BitVec 32 :=
  (orBytes mem addr 0 28 == 0,
    pack (mem (addr + 28)) (mem (addr + 29)) (mem (addr + 30)) (mem (addr + 31)))

/-- The helper reports fit exactly when the extracted decoder accepts, and
its low word is the big-endian address used by that decoder. -/
theorem fitU32_agrees (mem : ThumbByteLoop.Memory) (addr : Nat) (word : AddReference.WordBytes)
    (hmem : ∀ j : Fin 32, mem (addr + j.val) = (word.val[j.val]'(by simp)).bv) :
    let (fits, low) := fitU32 mem addr
    evm_ref.dest_index word = if fits then RustM.ok (.Some (UScalar.cast .Usize (⟨low⟩ : U32)))
      else RustM.ok .None := by
  have hlen : (word.val.take 28).length = 28 := by simp
  have h := orBytes_zero mem addr (word.val.take 28) (fun i hi => by
    rw [List.getElem_take]
    exact hmem ⟨i, by omega⟩) 0
  rw [hlen] at h
  have hor : orBytes mem addr 0 28 = 0 ↔ ((word.val.take 28).any fun b => b != 0#u8) = false :=
    h.trans ⟨And.right, fun hb => ⟨rfl, hb⟩⟩
  have hflag : (orBytes mem addr 0 28 == 0) = !(word.val.take 28).any (fun b => b != 0#u8) := by
    cases hb : (word.val.take 28).any (fun b => b != 0#u8)
    · exact beq_iff_eq.mpr (hor.mpr hb)
    · have hn : orBytes mem addr 0 28 ≠ 0 := fun he => Bool.noConfusion (hb.symm.trans (hor.mp he))
      exact beq_eq_false_iff_ne.mpr hn
  have hbyte (i : Nat) (hi : i < 32) : mem (addr + i) = (word.val[i]'(by simp [hi])).bv :=
    hmem ⟨i, hi⟩
  have hlo : pack (mem (addr + 28)) (mem (addr + 29)) (mem (addr + 30)) (mem (addr + 31)) =
      (StopRefinement.targetLow word).bv := by
    rw [hbyte 28 (by decide), hbyte 29 (by decide), hbyte 30 (by decide), hbyte 31 (by decide), pack_eq]
    unfold StopRefinement.targetLow Aeneas.Std.core.num.U32.from_be_bytes
    rfl
  dsimp only [fitU32]
  rw [hlo, hflag, StopRefinement.target_decode]
  cases (word.val.take 28).any (fun b => b != 0#u8) <;> rfl

end PicoEvm.ThumbJump
