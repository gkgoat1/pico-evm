import MpcRef.Verification.ByteLogic

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM mpc_ref

namespace MpcRef.Rv32Public

open ByteLogic (Bytes)

private theorem increment (i : Usize) (h : i.val < 32) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  have hfit : UScalar.inBounds .Usize (i.val + 1) := by
    change i.val + 1 < 2 ^ System.Platform.numBits
    rcases System.Platform.numBits_eq with hbits | hbits <;> rw [hbits] <;> omega
  have hs := UScalar.tryMkOpt_eq .Usize (i.val + 1)
  cases he : UScalar.tryMkOpt .Usize (i.val + 1) with
  | none => rw [he] at hs; exact (hs hfit).elim
  | some j =>
    rw [he] at hs
    refine ⟨j, ?_, hs.1⟩
    change UScalar.tryMk .Usize (i.val + (1#usize).val) = _
    rw [show (1#usize).val = 1 by scalar_tac]
    simp [UScalar.tryMk, he, ofOption]

private abbrev eqLoop := core.Array.Insts.CoreCmpPartialEqArray.eq_loop (N := 32#usize)
  core.U8.Insts.CoreCmpPartialEqU8

private theorem eq_zero_loop (a z : Bytes) (hz : z.val = List.replicate 32 (0#u8)) (i : Usize) :
    eqLoop a z i = ok ((a.val.drop i.val).all (· == 0#u8)) := by
  have hal : a.val.length = 32 := by simp
  have hzl : z.val.length = 32 := by simp
  have body_eq : eqLoop a z i = (do
      let r ← core.Array.Insts.CoreCmpPartialEqArray.eq_loop.body core.U8.Insts.CoreCmpPartialEqU8 a z i
      match r with
      | .done b => ok b
      | .cont j => eqLoop a z j) := by
    change loop (fun j => core.Array.Insts.CoreCmpPartialEqArray.eq_loop.body
      core.U8.Insts.CoreCmpPartialEqU8 a z j) i = _
    rw [Aeneas.Std.loop.eq_1]
    congr 1
    funext r
    cases r <;> rfl
  rw [body_eq]
  by_cases hi : i.val < 32
  · have ha : i.val < a.val.length := by omega
    have hza : i.val < z.val.length := by omega
    have hzero : z.val[i.val] = 0#u8 := by
      have he : z.val[i.val]? = some (0#u8) := by rw [hz, List.getElem?_replicate, ite_eq_left hi]
      exact Option.some.inj ((List.getElem?_eq_getElem hza).symm.trans he)
    have hidx (s : Bytes) (hs : i.val < s.val.length) :
        rust_primitives.slice.array_index s i = ok s.val[i.val] := by
      simp [rust_primitives.slice.array_index, Array.to_slice, Slice.index_usize, List.getElem?_eq_getElem hs]
    have hdrop := List.drop_eq_getElem_cons ha
    obtain ⟨j, hej, hj⟩ := increment i hi
    cases hb : (a.val[i.val] == 0#u8)
    · have hall : (a.val.drop i.val).all (· == 0#u8) = false := by
        rw [hdrop, List.all_cons, hb]; rfl
      have he : a.val[i.val] ≠ 0#u8 := fun h => by simp [h] at hb
      simp [core.Array.Insts.CoreCmpPartialEqArray.eq_loop.body, UScalar.lt_equiv,
        hi, hidx a ha, hidx z hza, hzero, core.U8.Insts.CoreCmpPartialEqU8, he, hall]
    · have hall : (a.val.drop i.val).all (· == 0#u8) = (a.val.drop j.val).all (· == 0#u8) := by
        conv_lhs => rw [hdrop, List.all_cons, hb]
        rw [hj]; rfl
      rw [hall]
      have hrec := eq_zero_loop a z hz j
      have he := LawfulBEq.eq_of_beq hb
      simpa [core.Array.Insts.CoreCmpPartialEqArray.eq_loop.body, UScalar.lt_equiv,
        hi, hidx a ha, hidx z hza, hzero, he, core.U8.Insts.CoreCmpPartialEqU8, hej] using hrec
  · have he : a.val.drop i.val = [] := List.drop_eq_nil_iff.mpr (by omega)
    simp [core.Array.Insts.CoreCmpPartialEqArray.eq_loop.body, UScalar.lt_equiv, hi, he]
termination_by 32 - i.val
decreasing_by omega

/-- The actual fast-path test compares every server byte to zero. -/
theorem is_public_eq (s : Share) : rv32.is_public s = ok (s.server.val.all (· == 0#u8)) := by
  obtain ⟨z, hz, hbytes⟩ := ByteLogic.repeat_zero
  simp only [rv32.is_public, hz, bind_ok, core.Array.Insts.CoreCmpPartialEqArray.eq]
  exact eq_zero_loop s.server z hbytes 0#usize

theorem is_public_true_iff (s : Share) :
    rv32.is_public s = ok true ↔ s.server.val = List.replicate 32 (0#u8) := by
  rw [is_public_eq]
  constructor
  · intro h
    refine List.eq_replicate_iff.mpr ⟨by simp, fun b hb => ?_⟩
    exact LawfulBEq.eq_of_beq (List.all_eq_true.mp (RustM.ok_injective h) b hb)
  · intro h
    exact congrArg ok (List.all_eq_true.mpr (fun b hb => by
      rw [(List.eq_replicate_iff.mp h).2 b hb]
      simp))

end MpcRef.Rv32Public
