import MpcRef.Verification.ByteRange

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open mpc_ref

namespace MpcRef.ByteLogic

abbrev Bytes := Array U8 32#usize
private abbrev State := ByteRange.Range × Bytes
private abbrev Body := State → RustM (ControlFlow State Bytes)

def atByte (op : U8 → U8 → U8) (a b : Bytes) (j : Nat) : Option U8 :=
  a.val[j]?.bind fun x => b.val[j]?.map (op x)

private theorem update_at (a : Bytes) (i : Usize) (v : U8) (hi : i.val < a.val.length) :
    a.update i v = ok (a.set i v) := by
  simp [Array.update, List.getElem?_eq_getElem hi]
  apply Aeneas.Std.Array.ext
  simp [Aeneas.Std.Array.set_val_eq]

private theorem loop_bytes (body : Body) (op : U8 → U8 → U8) (a b : Bytes)
    (hDone : ∀ r out, r.«end».val ≤ r.start.val → body (r, out) = ok (.done out))
    (hStep : ∀ r (out : Bytes) (hi : r.start.val < 32) k,
      ByteRange.next r = ok (some r.start, {r with start := k}) →
      body (r, out) = ok (.cont ({r with start := k}, out.set r.start
        (op (a.val[r.start.val]'(by simpa using hi)) (b.val[r.start.val]'(by simpa using hi))))))
    (r : ByteRange.Range) (out : Bytes) (hEnd : r.«end».val ≤ 32) :
    ∃ result, loop body (r, out) = ok result ∧
      ∀ j : Nat, result.val[j]? =
        if r.start.val ≤ j ∧ j < r.«end».val then atByte op a b j else out.val[j]? := by
  by_cases h : r.start.val < r.«end».val
  · obtain ⟨k, hk, hnext⟩ := ByteRange.next_succ r h
    have hi : r.start.val < 32 := by omega
    have ha : r.start.val < a.val.length := by simpa using hi
    have hb : r.start.val < b.val.length := by simpa using hi
    let v := op a.val[r.start.val] b.val[r.start.val]
    obtain ⟨result, hloop, hbytes⟩ := loop_bytes body op a b hDone hStep
      {r with start := k} (out.set r.start v) hEnd
    refine ⟨result, ?_, ?_⟩
    · rw [Aeneas.Std.loop.eq_1, hStep r out hi k hnext, bind_ok]
      exact hloop
    · intro j
      rw [hbytes j]
      dsimp only
      rw [Array.set_val_eq]
      by_cases hInside : k.val ≤ j ∧ j < r.«end».val
      · have hOrig : r.start.val ≤ j ∧ j < r.«end».val := by omega
        rw [ite_eq_left hInside, ite_eq_left hOrig]
      · by_cases hj : j = r.start.val
        · subst j
          rw [ite_eq_right hInside, ite_eq_left ⟨Nat.le_refl _, h⟩, List.getElem?_set_self (by simpa using hi)]
          simp [atByte, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, v]
        · have hOutside : ¬ (r.start.val ≤ j ∧ j < r.«end».val) := by omega
          rw [ite_eq_right hInside, ite_eq_right hOutside, List.getElem?_set_ne (Ne.symm hj)]
  · refine ⟨out, ?_, fun j => ?_⟩
    · rw [Aeneas.Std.loop.eq_1, hDone r out (by omega), bind_ok]
    · rw [ite_eq_right (by omega)]
termination_by r.«end».val - r.start.val
decreasing_by omega

/-- The extracted XOR loop writes the bytewise XOR on the iterator's interval. -/
theorem xor_loop_bytes (r : ByteRange.Range) (a b out : Bytes) (hEnd : r.«end».val ≤ 32) :
    ∃ result, mpc_ref.xor_loop r a b out = ok result ∧
      ∀ j : Nat, result.val[j]? =
        if r.start.val ≤ j ∧ j < r.«end».val then atByte (· ^^^ ·) a b j else out.val[j]? := by
  apply loop_bytes (fun (r, out) => mpc_ref.xor_loop.body a b r out) (· ^^^ ·) a b _ _ r out hEnd
  · intro r out h
    have hn := ByteRange.next_done r h
    simp [mpc_ref.xor_loop.body, show core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
      core.Usize.Insts.CoreIterRangeStep r = ok (core.option.Option.None, r) from hn]
  · intro r out hi k hnext
    have ha : r.start.val < a.val.length := by simpa using hi
    have hb : r.start.val < b.val.length := by simpa using hi
    simp [mpc_ref.xor_loop.body, show core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
      core.Usize.Insts.CoreIterRangeStep r = ok (core.option.Option.Some r.start, {r with start := k}) from hnext,
      Array.index_usize, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, lift, update_at _ _ _ (by simpa using hi)]

/-- The extracted AND loop writes the bytewise AND on the iterator's interval. -/
theorem and_loop_bytes (r : ByteRange.Range) (a b out : Bytes) (hEnd : r.«end».val ≤ 32) :
    ∃ result, mpc_ref.and_loop r a b out = ok result ∧
      ∀ j : Nat, result.val[j]? =
        if r.start.val ≤ j ∧ j < r.«end».val then atByte (· &&& ·) a b j else out.val[j]? := by
  apply loop_bytes (fun (r, out) => mpc_ref.and_loop.body a b r out) (· &&& ·) a b _ _ r out hEnd
  · intro r out h
    have hn := ByteRange.next_done r h
    simp [mpc_ref.and_loop.body, show core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
      core.Usize.Insts.CoreIterRangeStep r = ok (core.option.Option.None, r) from hn]
  · intro r out hi k hnext
    have ha : r.start.val < a.val.length := by simpa using hi
    have hb : r.start.val < b.val.length := by simpa using hi
    simp [mpc_ref.and_loop.body, show core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
      core.Usize.Insts.CoreIterRangeStep r = ok (core.option.Option.Some r.start, {r with start := k}) from hnext,
      Array.index_usize, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, lift, update_at _ _ _ (by simpa using hi)]

end MpcRef.ByteLogic
