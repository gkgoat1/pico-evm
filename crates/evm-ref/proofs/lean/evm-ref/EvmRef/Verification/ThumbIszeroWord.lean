import EvmRef.Verification.ThumbIszeroHelper
import EvmRef.Verification.StopRefinement
import EvmRef.Verification.ThumbPop

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM

namespace PicoEvm.ThumbIszeroWord

open PicoEvm.AddReference

/-- The word the ISZERO helper leaves in the destination: all zero, with the
last byte set to one when the operand is zero. -/
def iszeroWordWord (top : WordBytes) : WordBytes :=
  Aeneas.Std.Array.from
    (List.ofFn fun i : Fin 32 =>
      if i.val = 31 ∧ AddReference.decode top = 0 then (1#u8) else (0#u8))
    (by simp)

/-- A little-endian byte fold is zero iff every byte is zero. -/
theorem value_eq_zero_iff (bs : List (BitVec 8)) :
    PicoEvm.ThumbAdd.value bs = 0 ↔ ∀ b ∈ bs, b = 0 := by
  induction bs with
  | nil => simp [PicoEvm.ThumbAdd.value]
  | cons b bs ih =>
    simp only [PicoEvm.ThumbAdd.value]
    constructor
    · intro h
      have hb : b = 0 := by
        have hto : b.toNat = 0 := by omega
        exact BitVec.eq_of_toNat_eq (by simpa using hto)
      have hbs : PicoEvm.ThumbAdd.value bs = 0 := by omega
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb
      · exact ih.mp hbs x hx
    · intro h
      have hb := h b (List.mem_cons_self ..)
      have hbs : PicoEvm.ThumbAdd.value bs = 0 :=
        ih.mpr (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp [hb, hbs]

/-- A word decodes to zero iff every one of its bytes is zero. -/
theorem decode_zero_iff_bytes (top : WordBytes) :
    AddReference.decode top = 0 ↔ ∀ j : Fin 32, (top.val[j.val]'(by simp)).bv = 0 := by
  have hlen : (AddReference.bytes top).length = 32 := by
    simp [PicoEvm.AddReference.bytes]
  constructor
  · intro h j
    have hall : ∀ b ∈ AddReference.bytes top, b = 0 :=
      value_eq_zero_iff _ |>.mp ((PicoEvm.StopRefinement.decode_zero_iff top).mp h)
    have hmem : (top.val[j.val]'(by simp)).bv ∈ AddReference.bytes top := by
      refine List.mem_map.mpr ?_
      exact ⟨top.val[j.val]'(by simp), List.getElem_mem _, rfl⟩
    exact hall _ hmem
  · intro h
    apply (PicoEvm.StopRefinement.decode_zero_iff top).mpr
    apply value_eq_zero_iff _ |>.mpr
    intro b hb
    rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
    have hx' : x ∈ top.val := hx
    rw [List.mem_iff_getElem] at hx'
    obtain ⟨k, hk, rfl⟩ := hx'
    have hk32 : k < 32 := by rw [← PicoEvm.AddReference.size top]; exact hk
    exact h ⟨k, hk32⟩

/-- The helper's byte effect matches `iszeroWordWord` at the scratch word. -/
theorem iszeroWord_bytes (mem : PicoEvm.ThumbByteLoop.Memory) (dst src : Nat)
    (top : WordBytes)
    (hwm : PicoEvm.ThumbPop.WordMatch mem src top) :
    ∀ i : Fin 32,
      PicoEvm.ThumbIszeroHelper.iszeroWord mem dst src (dst + i.val) =
        (if i.val = 31 ∧ AddReference.decode top = 0 then (1 : BitVec 8) else 0) := by
  intro i
  rw [PicoEvm.ThumbIszeroHelper.iszeroWord_at mem dst src (dst + i.val)]
  have hin : dst ≤ dst + i.val ∧ dst + i.val < dst + 32 := by omega
  rw [if_pos hin]
  have hc : (dst + i.val = dst + 31 ∧ ∀ j < 32, mem (src + j) = 0) ↔
      (i.val = 31 ∧ AddReference.decode top = 0) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, (decode_zero_iff_bytes top).mpr ?_⟩
      intro j
      have := h2 j.val j.isLt
      rw [← this]
      exact (hwm ⟨j.val, j.isLt⟩).symm
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, ?_⟩
      intro j hj
      have hz := (decode_zero_iff_bytes top).mp h2 ⟨j, hj⟩
      rw [hwm ⟨j, hj⟩]
      exact hz
  by_cases h : (i.val = 31 ∧ AddReference.decode top = 0)
  · rw [if_pos (hc.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hc.mp h')), if_neg h]

end PicoEvm.ThumbIszeroWord

namespace PicoEvm.ThumbIszeroWord

/-- The helper word's bytes are 31 zeros and a last byte set iff the operand
is zero. -/
theorem bytes_iszeroWordWord (top : PicoEvm.AddReference.WordBytes) :
    PicoEvm.AddReference.bytes (iszeroWordWord top) =
      List.replicate 31 (0 : BitVec 8) ++
        [if PicoEvm.AddReference.decode top = 0 then (1 : BitVec 8) else 0] := by
  unfold iszeroWordWord PicoEvm.AddReference.bytes
  simp only [Aeneas.Std.Array.from_val]
  apply List.ext_getElem
  · simp [List.length_map, List.length_ofFn, List.length_replicate]
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_ofFn]
    simp only [List.getElem_replicate]
    by_cases hi : i = 31
    · subst hi
      simp only [Fin.val_mk, true_and, reduceIte]
      by_cases hd : PicoEvm.AddReference.decode top = 0
      · rw [if_pos hd, if_pos hd]
        rfl
      · rw [if_neg hd, if_neg hd]
        rfl
    · have hlt : i < 31 := by
        have h32 : i < (List.replicate 31 ((0 : BitVec 8)) ++ [if PicoEvm.AddReference.decode top = 0 then (1 : BitVec 8) else 0]).length := h2
        simp [List.length_replicate] at h32
        omega
      rw [if_neg (fun h => hi h.1)]
      rw [List.getElem_append_left hlt]
      exact (List.getElem_replicate (n := 31) (a := (0 : BitVec 8)) (i := i) (by simp [hlt])).symm

end PicoEvm.ThumbIszeroWord

namespace PicoEvm.ThumbIszeroWord

theorem value_replicate_zero (n : Nat) :
    PicoEvm.ThumbAdd.value (List.replicate n ((0 : BitVec 8))) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    simp only [PicoEvm.ThumbAdd.value]
    rw [ih]
    decide

/-- The helper word decodes to one exactly when the operand decodes to zero. -/
theorem decode_iszeroWordWord (top : PicoEvm.AddReference.WordBytes) :
    PicoEvm.AddReference.decode (iszeroWordWord top) =
      (if PicoEvm.AddReference.decode top = 0 then (1 : BitVec 256) else 0) := by
  rw [PicoEvm.AddReference.decode_value, bytes_iszeroWordWord]
  have hrev : (List.replicate 31 ((0 : BitVec 8)) ++
      [if PicoEvm.AddReference.decode top = 0 then (1 : BitVec 8) else 0]).reverse =
      (if PicoEvm.AddReference.decode top = 0 then (1 : BitVec 8) else 0) ::
        List.replicate 31 ((0 : BitVec 8)) := by
    rw [List.reverse_append, List.reverse_replicate]
    simp
  rw [hrev]
  simp only [PicoEvm.ThumbAdd.value, value_replicate_zero, Nat.mul_zero, Nat.add_zero]
  by_cases h : PicoEvm.AddReference.decode top = 0
  · rw [if_pos h, if_pos h]
    decide
  · rw [if_neg h, if_neg h]
    decide

end PicoEvm.ThumbIszeroWord

namespace PicoEvm.ThumbIszeroWord

/-- A word decoding to the zero-test value has the helper's bytes. -/
theorem bytes_iszero_eq {top w : PicoEvm.AddReference.WordBytes}
    (h : PicoEvm.AddReference.decode w =
      (if PicoEvm.AddReference.decode top = 0 then (1 : BitVec 256) else 0)) :
    PicoEvm.AddReference.bytes w = PicoEvm.AddReference.bytes (iszeroWordWord top) :=
  PicoEvm.StopRefinement.decode_inj (h.trans (decode_iszeroWordWord top).symm)

end PicoEvm.ThumbIszeroWord
