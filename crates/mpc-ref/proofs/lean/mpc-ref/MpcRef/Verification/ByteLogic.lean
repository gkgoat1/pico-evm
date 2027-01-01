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

private abbrev RepeatInst :=
  core.array.repeat.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT 32#usize core.U8.Insts.CoreCloneClone

private theorem repeat_go (s : Slice U8) (n k : Nat)
    (hs : s.val = List.replicate (n + k) (0#u8)) :
    ∃ rest : Slice U8, rest.val = List.replicate k (0#u8) ∧
      rust_primitives.slice.array_from_fn_go RepeatInst s n = ok (List.replicate n (0#u8), rest) := by
  induction n generalizing k with
  | zero => exact ⟨s, by simpa only [Nat.zero_add] using hs, rfl⟩
  | succ n ih =>
    obtain ⟨tail, htail, hgo⟩ := ih (k + 1) (by rw [hs, show n + 1 + k = n + (k + 1) by omega])
    have hk : k ≤ Usize.max := by have hf := tail.property; rw [htail, List.length_replicate] at hf; omega
    let rest := Slice.from (List.replicate k (0#u8)) (by simpa using hk)
    have hpop (i : Usize) : RepeatInst.call_mut tail i = ok (0#u8, rest) := by
      simp [core.array.repeat.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT.call_mut,
        rust_primitives.sequence.seq_remove, htail, List.replicate_succ, rest]
      rfl
    refine ⟨rest, Slice.from_val _ _, ?_⟩
    simp only [rust_primitives.slice.array_from_fn_go, hgo]
    refine (Aeneas.Std.bind_ok _ _).trans ?_
    change (do
      let q ← RepeatInst.call_mut tail ⟨BitVec.ofNat _ n⟩
      ok (List.replicate n (0#u8) ++ [q.1], q.2)) = _
    rw [hpop]
    refine (Aeneas.Std.bind_ok _ _).trans ?_
    rw [List.replicate_succ']
    rfl

/-- The extracted repeat constructs the canonical all-zero byte array. -/
theorem repeat_zero : ∃ out : Bytes,
    core.array.repeat 32#usize core.U8.Insts.CoreCloneClone 0#u8 = ok out ∧
      out.val = List.replicate 32 (0#u8) := by
  have hsize : 32 ≤ Usize.max := by scalar_tac
  let s := Slice.from (List.replicate 32 (0#u8)) (by simpa using hsize)
  have hclone (l : List U8) : l.mapM core.U8.Insts.CoreCloneClone.clone = ok l := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp [List.mapM_cons, core.U8.Insts.CoreCloneClone.clone, ih]
      rw [← pure_tc_eq xs, map_pure, pure_tc_eq]
  have hcreate : rust_primitives.sequence.seq_create core.U8.Insts.CoreCloneClone 0#u8 32#usize = ok s := by
    simp [rust_primitives.sequence.seq_create, hclone, RustM.match.ok, hsize, s]
    rfl
  obtain ⟨rest, _, hgo⟩ := repeat_go s 32 0 (Slice.from_val _ _)
  refine ⟨Array.make 32#usize (List.replicate 32 (0#u8)), ?_, rfl⟩
  rw [core.array.repeat, hcreate]
  refine (Aeneas.Std.bind_ok _ _).trans ?_
  unfold rust_primitives.slice.array_from_fn
  have hn : (32#usize).val = 32 := by scalar_tac
  have hgo' : rust_primitives.slice.array_from_fn_go RepeatInst s (32#usize).val =
      ok (List.replicate 32 (0#u8), rest) := by rw [hn]; exact hgo
  rw [hgo']
  refine (Aeneas.Std.bind_ok _ _).trans ?_
  simp [hn, Array.make]

private theorem atByte_outside (op : U8 → U8 → U8) (a b : Bytes) (j : Nat) (h : 32 ≤ j) :
    atByte op a b j = none := by
  unfold atByte
  rw [List.getElem?_eq_none (by simpa using h)]
  rfl

/-- The full extracted XOR returns the bytewise result at all 32 positions. -/
theorem xor_bytes (a b : Bytes) :
    ∃ result, mpc_ref.xor a b = ok result ∧ ∀ j : Nat, result.val[j]? = atByte (· ^^^ ·) a b j := by
  obtain ⟨out, ho, _⟩ := repeat_zero
  obtain ⟨result, hr, hb⟩ := xor_loop_bytes ⟨0#usize, 32#usize⟩ a b out (by scalar_tac)
  refine ⟨result, by simp only [mpc_ref.xor, ho, bind_ok, hr], fun j => ?_⟩
  have he : result.val[j]? = if j < 32 then atByte (· ^^^ ·) a b j else out.val[j]? := by simpa using hb j
  by_cases h : j < 32
  · rwa [ite_eq_left h] at he
  · rw [atByte_outside _ _ _ _ (Nat.le_of_not_gt h), List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h)]

/-- The full extracted AND returns the bytewise result at all 32 positions. -/
theorem and_bytes (a b : Bytes) :
    ∃ result, mpc_ref.and a b = ok result ∧ ∀ j : Nat, result.val[j]? = atByte (· &&& ·) a b j := by
  obtain ⟨out, ho, _⟩ := repeat_zero
  obtain ⟨result, hr, hb⟩ := and_loop_bytes ⟨0#usize, 32#usize⟩ a b out (by scalar_tac)
  refine ⟨result, by simp only [mpc_ref.and, ho, bind_ok, hr], fun j => ?_⟩
  have he : result.val[j]? = if j < 32 then atByte (· &&& ·) a b j else out.val[j]? := by simpa using hb j
  by_cases h : j < 32
  · rwa [ite_eq_left h] at he
  · rw [atByte_outside _ _ _ _ (Nat.le_of_not_gt h), List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h)]

end MpcRef.ByteLogic
