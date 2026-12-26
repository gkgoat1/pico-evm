module

public import EvmRef.Verification.StopRefinement

/-!
# The extracted PUSH2..PUSH32 helper

`push_immediate` at `crates/evm-ref/src/lib.rs` mirrors the firmware's
`op_push` loop (`evm.S:1048`): the immediate width is `op - 0x5f`, the word is
big-endian and right-aligned, the PC advances `n + 1`, and a truncated
immediate is `Invalid` (the firmware's status 2).

This module characterizes the extracted loop as `loopWord` and lifts it to the
extracted step. Scope: the reference behaviour; the model bridge for
`Bytecode.readPush` and the firmware handler remain separate obligations.
-/

@[expose] public section

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open evm_ref
open PicoEvm.StopRefinement

namespace PicoEvm.PushImmediate

abbrev WB := Array U8 32#usize

/-- The word after `k` iterations of the extracted immediate loop: `32 - n`
leading zeros, the `k` bytes read so far, and `n - k` trailing zeros. -/
def loopWord (c : CoreModels.alloc.vec.Vec U8) (s n k : Nat) : List U8 :=
  List.replicate (32 - n) 0#u8 ++
    (List.range k).map (fun i => c.val.getD (s + 1 + i) 0#u8) ++
    List.replicate (n - k) 0#u8

theorem usixtyfour_le : (64 : Nat) ≤ Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;>
    simp [Usize.max, Usize.numBits, UScalarTy.numBits, h]

theorem code_len_le (c : CoreModels.alloc.vec.Vec U8) : c.val.length ≤ Usize.max := by
  have h := c.property
  have hlen : (Slice.len c).val = c.val.length := Slice.len_val c
  have hmax : (Slice.len c).val ≤ Usize.max := by scalar_tac
  omega

private theorem array_set_val (a : WB) (i : Usize) (hi : i.val < 32) (d : U8) :
    ∃ a', a.update i d = ok a' ∧ a'.val = a.val.set i.val d := by
  have ho : i.val < a.val.length := by rw [a.property]; exact hi
  refine ⟨Array.from (a.val.set i.val d) (by have := a.property; simp [*]), ?_,
    Array.from_val _ _⟩
  simp [Aeneas.Std.Array.update, List.getElem?_eq_getElem ho]

theorem loopWord_length (c : CoreModels.alloc.vec.Vec U8) (s n k : Nat)
    (hn : n ≤ 32) (hk : k ≤ n) : (loopWord c s n k).length = 32 := by
  simp only [loopWord, List.length_append, List.length_map, List.length_range,
    List.length_replicate]
  omega

theorem loopWord_zero (c : CoreModels.alloc.vec.Vec U8) (s n : Nat) (hn : n ≤ 32) :
    loopWord c s n 0 = List.replicate 32 0#u8 := by
  simp only [loopWord, List.range_zero, List.map_nil, List.append_nil, Nat.sub_zero]
  have h : 32 - n + n = 32 := by omega
  rw [List.replicate_append_replicate, h]

theorem loopWord_at (c : CoreModels.alloc.vec.Vec U8) (s n k j : Nat)
    (hn : n ≤ 32) (hk : k ≤ n) (hj : j < 32) :
    (loopWord c s n k)[j]'(by rw [loopWord_length c s n k hn hk]; exact hj) =
      if 32 - n ≤ j ∧ j < 32 - n + k
      then c.val.getD (s + 1 + (j - (32 - n))) 0#u8 else 0#u8 := by
  have hL := loopWord_length c s n k hn hk
  simp only [loopWord] at hL ⊢
  have h1 : (List.replicate (32 - n) 0#u8 ++ List.map (fun i => c.val.getD (s + 1 + i) 0#u8)
      (List.range k) ++ List.replicate (n - k) 0#u8) =
      List.replicate (32 - n) 0#u8 ++ (List.map (fun i => c.val.getD (s + 1 + i) 0#u8)
      (List.range k) ++ List.replicate (n - k) 0#u8) := List.append_assoc _ _ _
  simp only [h1]
  by_cases hlt : j < 32 - n
  · simp only [List.getElem_append_left (by simpa using hlt : j < (List.replicate (32 - n) 0#u8).length),
      List.getElem_replicate]
    exact (ite_eq_right (by omega)).symm
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_replicate]
    by_cases hk2 : j - (32 - n) < k
    · simp only [List.getElem_append_left (by
          simp only [List.length_map, List.length_range]; omega : j - (32 - n) <
          (List.map (fun i => c.val.getD (s + 1 + i) 0#u8) (List.range k)).length),
        List.getElem_map, List.getElem_range]
      exact (ite_eq_left (by omega)).symm
    · simp only [List.getElem_append_right (by
          simp only [List.length_map, List.length_range]; omega :
            (List.map (fun i => c.val.getD (s + 1 + i) 0#u8) (List.range k)).length ≤
            j - (32 - n)),
        List.length_map, List.length_range, List.getElem_replicate]
      exact (ite_eq_right (by omega)).symm

theorem loopWord_succ (c : CoreModels.alloc.vec.Vec U8) (s n k : Nat)
    (hn : n ≤ 32) (hk : k < n) :
    (loopWord c s n k).set (32 - n + k) (c.val.getD (s + 1 + k) 0#u8) =
      loopWord c s n (k + 1) := by
  apply List.ext_getElem
  · simp [loopWord_length c s n k (by omega) (by omega),
      loopWord_length c s n (k + 1) hn (by omega)]
  · intro j hj1 hj2
    have hj2' : j < 32 := by rw [loopWord_length c s n (k + 1) hn (by omega)] at hj2; omega
    have hj1' : j < 32 := by
      rw [List.length_set] at hj1
      rw [loopWord_length c s n k (by omega) (by omega)] at hj1
      omega
    rw [List.getElem_set]
    rw [loopWord_at c s n (k + 1) j hn (by omega) hj2',
      loopWord_at c s n k j (by omega) (by omega) hj1']
    by_cases hje : j = 32 - n + k
    · subst hje
      simp only [Nat.add_sub_cancel_left, ite_true]
      rw [ite_eq_left (by omega : 32 - n ≤ 32 - n + k ∧ 32 - n + k < 32 - n + (k + 1))]
    · rw [ite_eq_right (by omega : ¬ (32 - n + k = j))]
      by_cases h : 32 - n ≤ j ∧ j < 32 - n + k
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- One loop iteration at the word-shape level. -/
private theorem push_loop_body (c : CoreModels.alloc.vec.Vec U8) (s n : Usize)
    (hn : n.val ≤ 32) (hbound : s.val + n.val < c.val.length)
    (k : Usize) (hk : k.val < n.val) (w : WB) (hw : w.val = loopWord c s.val n.val k.val) :
    ∃ w', evm_ref.push_immediate_loop.body c s n w k =
      ok (ControlFlow.cont (w', k.wrapping_add 1#usize)) ∧
      w'.val = loopWord c s.val n.val (k.val + 1) := by
  have hcmax := code_len_le c
  have hkmax : k.val ≤ Usize.max := by scalar_tac
  have hsmax : s.val + 1 ≤ Usize.max := by
    have hs : s.val ≤ Usize.max := by scalar_tac
    omega
  have hone : (1#usize : Usize).val = 1 := by decide
  obtain ⟨i3, hi3, hi3v⟩ := pc_add s 1#usize hsmax
  obtain ⟨i4, hi4, hi4v⟩ := pc_add i3 k (by omega)
  have hidxv : i4.val = s.val + 1 + k.val := by omega
  have hcode : i4.val < c.val.length := by omega
  have h32 : (32#usize : Usize).val = 32 := by decide
  obtain ⟨i5, hi5, hi5v⟩ := uscalar_sub_val (32#usize) n (by omega)
  have h6max : i5.val + k.val ≤ Usize.max := by
    have h5 : i5.val = 32 - n.val := by omega
    have h64 := usixtyfour_le
    omega
  obtain ⟨i6, hi6, hi6v⟩ := pc_add i5 k h6max
  have hi6' : i6.val = 32 - n.val + k.val := by rw [hi6v, hi5v, h32]
  have hi6lt : i6.val < 32 := by omega
  have hread : alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT U8) c i4 = ok c.val[i4.val] :=
    vec_index_ok c i4 hcode
  have hbyte : c.val[i4.val] = c.val.getD (s.val + 1 + k.val) 0#u8 := by
    rw [← hidxv]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcode]
  obtain ⟨a, hupd, hav⟩ := array_set_val w i6 hi6lt c.val[i4.val]
  have hset : (loopWord c s.val n.val k.val).set (32 - n.val + k.val)
      (c.val.getD (s.val + 1 + k.val) 0#u8) = loopWord c s.val n.val (k.val + 1) :=
    loopWord_succ c s.val n.val k.val (by omega) hk
  obtain ⟨k1, hk1, hk1v⟩ := pc_add k 1#usize (by omega)
  have hwrap : k1 = k.wrapping_add 1#usize := by
    apply UScalar.eq_of_val_eq
    rw [hk1v, Usize.wrapping_add_val_eq]
    apply (Nat.mod_eq_of_lt _).symm
    rw [UScalar.size_UScalarTyUsize, Usize.size]
    have hpow : 32 < 2^Usize.numBits := by
      have hu : Usize.numBits = 32 ∨ Usize.numBits = 64 := by
        rw [Usize.numBits, UScalarTy.Usize_numBits_eq]
        exact System.Platform.numBits_eq
      rcases hu with hu | hu <;> simp [hu]
    have hmax : Usize.max = 2^Usize.numBits - 1 := by rw [Usize.max]
    omega
  refine ⟨a, ?_, ?_⟩
  · simp only [evm_ref.push_immediate_loop.body, hi3, hi4, hi5, hi6, hread, hupd,
      UScalar.lt_equiv, hk, ite_true, Aeneas.Std.bind_ok]
    rw [hk1, hwrap]
    simp [Aeneas.Std.bind_ok]
  · rw [hav, hw, hi6', hbyte, hset]

/-- At the end of the loop the body reports `done`. -/
private theorem push_loop_body_done (c : CoreModels.alloc.vec.Vec U8) (s n : Usize)
    (k : Usize) (hk : k.val = n.val) (w : WB) :
    evm_ref.push_immediate_loop.body c s n w k = ok (ControlFlow.done w) := by
  have hnot : ¬ (k < n) := by
    intro h
    have := (UScalar.lt_equiv k n).mp h
    omega
  simp [evm_ref.push_immediate_loop.body, hnot]

/-- The extracted loop fills the immediate bytes into the word. -/
theorem push_loop (c : CoreModels.alloc.vec.Vec U8) (s n : Usize)
    (hn : n.val ≤ 32) (hbound : s.val + n.val < c.val.length) :
    ∀ m : Nat, ∀ k : Usize, k.val ≤ n.val → n.val - k.val = m → ∀ w : WB,
      w.val = loopWord c s.val n.val k.val →
      ∃ r : WB, evm_ref.push_immediate_loop c s n w k = ok r ∧
        r.val = loopWord c s.val n.val n.val := by
  intro m
  induction m with
  | zero =>
    intro k hk hsub w hw
    have hke : k.val = n.val := by omega
    refine ⟨w, ?_, by rw [hw, hke]⟩
    have hbody := push_loop_body_done c s n k hke w
    rw [evm_ref.push_immediate_loop, Aeneas.Std.loop.eq_1]
    simp only [hbody, Aeneas.Std.bind_ok]
  | succ m ih =>
    intro k hk hsub w hw
    have hklt : k.val < n.val := by omega
    obtain ⟨w', hbody, hwv⟩ := push_loop_body c s n hn hbound k hklt w hw
    have hone : (1#usize : Usize).val = 1 := by decide
    have hkmax : k.val ≤ Usize.max := by scalar_tac
    have h64 := usixtyfour_le
    have hkm : (k.wrapping_add 1#usize).val = k.val + 1 := by
      rw [Usize.wrapping_add_val_eq]
      apply Nat.mod_eq_of_lt
      rw [UScalar.size_UScalarTyUsize, Usize.size]
      have hmax : Usize.max = 2^Usize.numBits - 1 := by rw [Usize.max]
      omega
    have hle : (k.wrapping_add 1#usize).val ≤ n.val := by omega
    have hsub' : n.val - (k.wrapping_add 1#usize).val = m := by omega
    obtain ⟨r, hr, hrv⟩ := ih (k.wrapping_add 1#usize) hle hsub' w' (by rw [hwv, hkm])
    refine ⟨r, ?_, hrv⟩
    rw [evm_ref.push_immediate_loop, Aeneas.Std.loop.eq_1]
    simp only [hbody, Aeneas.Std.bind_ok]
    exact hr

/-- The step dispatch reaches `push_immediate` for `0x61..0x7f`. -/
theorem push_immediate_body (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (op : U8)
    (hop : m.code.val[m.pc.val] = op) (hlo : 97 ≤ op.val) (hhi : op.val ≤ 127) :
    evm_ref.step m = (do
      let m1 ← evm_ref.push_immediate m op
      ok (m1.status, m1)) := by
  have hidx : alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT U8) m.code m.pc = ok op := by
    rw [vec_index_ok m.code m.pc hpc]
    exact congrArg ok hop
  unfold evm_ref.step
  simp [hrun, core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq,
    alloc.vec.Vec.len, rust_primitives.sequence.seq_len, UScalar.le_equiv,
    Nat.not_le.mpr hpc, hidx]
  split
  all_goals
    first
    | (exfalso; exact absurd hlo (by decide))
    | (rw [ite_eq_right (by omega : ¬ (128 ≤ op.val)),
        ite_eq_right (by omega : ¬ (144 ≤ op.val)),
        ite_eq_left hlo, ite_eq_left hhi])


/-- PUSH2..PUSH32 over the extracted step: a present immediate pushes the
big-endian right-aligned word and advances `n + 1`; a truncated one leaves the
machine `Invalid` without moving the PC. -/
theorem reference_push_immediate (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (op : U8)
    (hop : m.code.val[m.pc.val] = op) (hlo : 97 ≤ op.val) (hhi : op.val ≤ 127)
    (hspace : m.stack.val.length + 1 ≤ Usize.max)
    (hfit : m.pc.val + (op.val - 95) + 1 ≤ Usize.max) :
    ∃ n : Usize, n.val = op.val - 95 ∧
      ((m.pc.val + n.val < m.code.val.length ∧
        ∃ (w : WB) (p : Usize) (stk : Slice (WB)),
          w.val = loopWord m.code m.pc.val n.val n.val ∧
          p.val = m.pc.val + n.val + 1 ∧ stk.val = m.stack.val ++ [w] ∧
          evm_ref.step m = ok (.Running, { m with pc := p, stack := stk })) ∨
       (m.code.val.length ≤ m.pc.val + n.val ∧
          evm_ref.step m = ok (.Invalid, { m with status := .Invalid }))) := by
  have h95 : (95#u8 : U8).val = 95 := by decide
  obtain ⟨i', hi', hi'v⟩ := u8_sub_val op (95#u8) (by omega)
  let n : Usize := UScalar.cast .Usize i'
  have hn : n.val = op.val - 95 := by
    change (UScalar.cast .Usize i').val = op.val - 95
    rw [UScalar.cast_val_eq]
    show i'.val % 2^UScalarTy.Usize.numBits = op.val - 95
    rw [hi'v, h95]
    have hbits : UScalarTy.Usize.numBits = 32 ∨ UScalarTy.Usize.numBits = 64 := by
      rw [UScalarTy.Usize_numBits_eq]
      exact System.Platform.numBits_eq
    refine Nat.mod_eq_of_lt ?_
    rcases hbits with hb | hb <;> rw [hb] <;> omega
  refine ⟨n, hn, ?_⟩
  have hbody := push_immediate_body m hrun hpc op hop hlo hhi
  have hn32 : n.val ≤ 32 := by rw [hn]; omega
  have hmax : m.pc.val + n.val ≤ Usize.max := by rw [hn]; omega
  obtain ⟨i1, hi1, hi1v⟩ := pc_add m.pc n hmax
  have hmk : i1 ≥ (Slice.len m.code : Usize) ↔ m.code.val.length ≤ m.pc.val + n.val := by
    show (Slice.len m.code : Usize) ≤ i1 ↔ _
    rw [UScalar.le_equiv]
    have hsl : (Slice.len m.code : Usize).val = m.code.val.length := Slice.len_val m.code
    have hv : i1.val = m.pc.val + n.val := hi1v
    constructor <;> intro h <;> omega
  by_cases hshort : m.pc.val + n.val < m.code.val.length
  · obtain ⟨w0, hw0⟩ : ∃ w0 : WB, evm_ref.word_u8 0#u8 = ok w0 := ⟨_, rfl⟩
    let w' : WB := Array.from (loopWord m.code m.pc.val n.val n.val)
      (loopWord_length m.code m.pc.val n.val n.val (by omega) (by omega))
    have hw'val : w'.val = loopWord m.code m.pc.val n.val n.val := Array.from_val _ _
    have hw0v : w0.val = loopWord m.code m.pc.val n.val 0 := by
      have hz : w0.val = List.replicate 32 0#u8 := by
        rw [← RustM.ok_injective hw0]
        rfl
      rw [hz, loopWord_zero _ _ _ (by omega)]
    have h0 : (0#usize : Usize).val = 0 := by decide
    obtain ⟨w, hloop, hwv⟩ :=
      push_loop m.code m.pc n (by omega) hshort n.val (0#usize) (by omega) (by omega) w0
        (by rw [hw0v, h0])
    have hw : w = w' := Array.eq_iff _ _ |>.mpr (hwv.trans hw'val.symm)
    let stk := Slice.from (m.stack.val ++ [w']) (by simpa using hspace)
    have hpush : evm_ref.push m w' = ok { m with stack := stk } := by
      simp [evm_ref.push, alloc.vec.Vec.push, rust_primitives.sequence.seq_push, hspace, stk]
      erw [Aeneas.Std.bind_ok]
    have hnmax : n.val + 1 ≤ Usize.max := by
      have h32 : 33 ≤ Usize.max := by
        have h64 := usixtyfour_le
        omega
      omega
    obtain ⟨i3, hi3, hi3v⟩ := pc_add n 1#usize hnmax
    have hone : (1#usize : Usize).val = 1 := by decide
    have hi3v' : i3.val = n.val + 1 := by omega
    have hpc2 : m.pc.val + i3.val ≤ Usize.max := by omega
    obtain ⟨i4, hi4, hi4v⟩ := pc_add m.pc i3 hpc2
    have hi4v' : i4.val = m.pc.val + n.val + 1 := by omega
    left
    refine ⟨hshort, w', i4, stk, hw'val, hi4v', Slice.from_val _ _, ?_⟩
    rw [hbody]
    have hlen2 : alloc.vec.Vec.len m.code = ok (Slice.len m.code) := by
      rw [CoreModels.alloc.vec.Vec.len, CoreModels.rust_primitives.sequence.seq_len]
    have hi1' : (m.pc + n) = ok i1 := hi1
    have hbyte : (UScalar.cast .Usize i') = n := rfl
    have hnotge : ¬ (i1 ≥ Slice.len m.code) := by
      rw [hmk]; omega
    simp only [evm_ref.push_immediate, hi', Aeneas.Std.bind_ok, Aeneas.Std.lift,
      hbyte, hi1', hlen2, hnotge, ite_false,
      hw0, hloop, hi3]
    rw [hw]
    simp only [hpush, Aeneas.Std.bind_ok, hi4]
    rw [hrun]
  · right
    refine ⟨Nat.not_lt.mp hshort, ?_⟩
    rw [hbody]
    have hlen2 : alloc.vec.Vec.len m.code = ok (Slice.len m.code) := by
      rw [CoreModels.alloc.vec.Vec.len, CoreModels.rust_primitives.sequence.seq_len]
    have hi1' : (m.pc + n) = ok i1 := hi1
    have hbyte : (UScalar.cast .Usize i') = n := rfl
    have hge : i1 ≥ Slice.len m.code := hmk.mpr (Nat.le_of_not_lt hshort)
    simp only [evm_ref.push_immediate, hi', Aeneas.Std.bind_ok, Aeneas.Std.lift,
      hbyte, hi1', hlen2, hge, ite_true, Aeneas.Std.bind_ok]

end PicoEvm.PushImmediate
