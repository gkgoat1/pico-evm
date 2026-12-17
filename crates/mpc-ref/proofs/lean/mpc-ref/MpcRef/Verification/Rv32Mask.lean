import MpcRef.Verification.ByteRange
import MpcRef.Verification.RegisterLogic
import MpcRef.Verification.BeaverBytes

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open mpc_ref

namespace MpcRef.Rv32Mask

private theorem update_zero (a : Array U8 32#usize) (i : Usize) (hi : i.val < 32) :
    a.update i 0#u8 = ok (a.set i 0#u8) := by
  have h : i.val < a.val.length := by simpa using hi
  simp [Array.update, List.getElem?_eq_getElem h]
  apply Aeneas.Std.Array.ext
  simp [Aeneas.Std.Array.set_val_eq]

private theorem mask_byte (a : Array U8 32#usize) (i : Usize) (j : Nat) (hi : i.val < 32) :
    (a.set i 0#u8).val[j]? = if j = i.val then some 0#u8 else a.val[j]? := by
  rw [Array.set_val_eq]
  by_cases h : j = i.val
  · subst j
    have hb : i.val < a.val.length := by simpa using hi
    rw [List.getElem?_set_self hb, ite_eq_left (show i.val = i.val from rfl)]
  · rw [ite_eq_right h, List.getElem?_set_ne (Ne.symm h)]

private theorem mask_loop (r : ByteRange.Range) (s : Share) (hend : r.«end».val ≤ 32) :
    ∃ out, rv32.mask_low32_loop r s = ok out ∧
      ∀ j : Nat,
        out.device.val[j]? = (if r.start.val ≤ j ∧ j < r.«end».val then some 0#u8 else s.device.val[j]?) ∧
        out.server.val[j]? = (if r.start.val ≤ j ∧ j < r.«end».val then some 0#u8 else s.server.val[j]?) := by
  by_cases h : r.start.val < r.«end».val
  · obtain ⟨k, hk, hn⟩ := ByteRange.next_succ r h
    let updated : Share := ⟨s.device.set r.start 0#u8, s.server.set r.start 0#u8⟩
    obtain ⟨out, hr, hbytes⟩ := mask_loop {r with start := k} updated hend
    have hb : r.start.val < 32 := by omega
    refine ⟨out, ?_, ?_⟩
    · conv_lhs => unfold rv32.mask_low32_loop
      rw [Aeneas.Std.loop.eq_1]
      dsimp only
      change (do let result ← rv32.mask_low32_loop.body r s; _) = _
      have he : rv32.mask_low32_loop.body r s = ok (.cont ({r with start := k}, updated)) := by
        simp [rv32.mask_low32_loop.body, show
          core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next core.Usize.Insts.CoreIterRangeStep r =
            ok (core.option.Option.Some r.start, {r with start := k}) from hn,
          updated, update_zero _ _ hb]
      rw [he]
      refine (Aeneas.Std.bind_ok _ _).trans ?_
      exact hr
    · intro j
      obtain ⟨hd, hs⟩ := hbytes j
      dsimp only at hd hs
      rw [hd, hs]
      change (if k.val ≤ j ∧ j < r.«end».val then _ else (s.device.set r.start 0#u8).val[j]?) = _ ∧
        (if k.val ≤ j ∧ j < r.«end».val then _ else (s.server.set r.start 0#u8).val[j]?) = _
      rw [mask_byte _ _ _ hb, mask_byte _ _ _ hb]
      by_cases hnext : k.val ≤ j ∧ j < r.«end».val
      · have horig : r.start.val ≤ j ∧ j < r.«end».val := by omega
        simp only [hnext, horig, ite_true, and_self]
      · by_cases hj : j = r.start.val
        · subst j
          simp [h]
        · have hnorig : ¬ (r.start.val ≤ j ∧ j < r.«end».val) := by omega
          simp only [hnext, hj, hnorig, ite_false, and_self]
  · refine ⟨s, ?_, fun j => ?_⟩
    · unfold rv32.mask_low32_loop
      rw [Aeneas.Std.loop.eq_1]
      dsimp only
      have he : rv32.mask_low32_loop.body r s = ok (.done s) := by
        simp [rv32.mask_low32_loop.body, show
          core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next core.Usize.Insts.CoreIterRangeStep r =
            ok (core.option.Option.None, r) from ByteRange.next_done r (by omega)]
      simp only [he, bind_ok]
    · have hn : ¬ (r.start.val ≤ j ∧ j < r.«end».val) := by omega
      simp only [hn, ite_false, and_self]
termination_by r.«end».val - r.start.val
decreasing_by omega

/-- The mask zeros the high 28 bytes of both shares and keeps the low four. -/
theorem mask_low32_bytes (s : Share) :
    ∃ out, rv32.mask_low32 s = ok out ∧
      ∀ j : Nat,
        out.device.val[j]? = (if j < 28 then some 0#u8 else s.device.val[j]?) ∧
        out.server.val[j]? = (if j < 28 then some 0#u8 else s.server.val[j]?) := by
  obtain ⟨out, he, hb⟩ := mask_loop ⟨0#usize, 28#usize⟩ s (by scalar_tac)
  refine ⟨out, he, fun j => ?_⟩
  simpa using hb j

/-- The byte-level observer sees zeros above the low word and the original bytes within it. -/
theorem mask_low32_lanes (s : Share) :
    ∃ out, rv32.mask_low32 s = ok out ∧ ∀ j : Fin 32,
      BeaverBytes.byte out.device j = (if j.val < 28 then 0 else BeaverBytes.byte s.device j) ∧
      BeaverBytes.byte out.server j = (if j.val < 28 then 0 else BeaverBytes.byte s.server j) := by
  obtain ⟨out, he, hb⟩ := mask_low32_bytes s
  refine ⟨out, he, fun j => ?_⟩
  have byte_eq (a b : Array U8 32#usize)
      (h : a.val[j.val]? = (if j.val < 28 then some 0#u8 else b.val[j.val]?)) :
      BeaverBytes.byte a j = (if j.val < 28 then 0 else BeaverBytes.byte b j) := by
    have ha : j.val < a.val.length := by simp
    have ht : j.val < b.val.length := by simp
    by_cases hj : j.val < 28
    · simp only [hj, ite_true, List.getElem?_eq_getElem ha, Option.some.injEq] at h
      rw [ite_eq_left hj]
      exact congrArg UScalar.bv h
    · simp only [hj, ite_false, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem ht,
        Option.some.injEq] at h
      rw [ite_eq_right hj]
      exact congrArg UScalar.bv h
  exact ⟨byte_eq _ _ (hb j.val).1, byte_eq _ _ (hb j.val).2⟩

private theorem lowWord_congr (a b : Array U8 32#usize)
    (h : ∀ j : Nat, 28 ≤ j → a.val[j]? = b.val[j]?) :
    RegisterLogic.lowWord a = RegisterLogic.lowWord b := by
  unfold RegisterLogic.lowWord
  simp only [List.getElem!_eq_getElem?_getD, h 28 (by decide), h 29 (by decide),
    h 30 (by decide), h 31 (by decide)]

/-- Clearing the upper bytes preserves each lane's low word, hence also
preserves the reconstructed RV32 value. -/
theorem mask_low32_open (s : Share) :
    ∃ out, rv32.mask_low32 s = ok out ∧
      rv32.low32_pair out = rv32.low32_pair s ∧ rv32.clear_u32 out = rv32.clear_u32 s := by
  obtain ⟨out, he, hb⟩ := mask_low32_bytes s
  have hd := lowWord_congr out.device s.device (fun j hj =>
    (hb j).1.trans (ite_eq_right (Nat.not_lt_of_ge hj)))
  have hs := lowWord_congr out.server s.server (fun j hj =>
    (hb j).2.trans (ite_eq_right (Nat.not_lt_of_ge hj)))
  exact ⟨out, he, by simp only [RegisterLogic.low32_pair_correct, hd, hs],
    by simp only [RegisterLogic.clear_u32_correct, hd, hs]⟩

end MpcRef.Rv32Mask
