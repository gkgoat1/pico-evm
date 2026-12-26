module

public import EvmRef.Assumptions.EvmModel
public import EvmRef.Extraction
public import EvmRef.Verification.ThumbDispatch
public import EvmRef.Verification.MulReference
public import EvmRef.Verification.ThumbSub
public import EvmRef.Verification.XorReference
public import EvmRef.Verification.BitwiseReference
public import EvmRef.Verification.SignExtendReference

@[expose] public section
open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open evm_ref

namespace PicoEvm.StopRefinement

private theorem code_index (code : Slice U8) (pc : Usize) (h : pc.val < code.val.length) :
    alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT U8) code pc =
      ok code.val[pc.val] := by
  simp [alloc.vec.Vec.Insts.CoreOpsIndexIndex.index,
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref,
    alloc.vec.Vec.as_slice, rust_primitives.sequence.seq_to_slice,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_index,
    UScalar.lt_equiv, Slice.index_usize, h]

/-- At a valid STOP byte, the extracted reference halts without modifying
its code, stack, or PC. The two PCs (bytecode and Thumb) are distinct. -/
theorem reference_stop (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 0#u8) :
    evm_ref.step m = ok (Status.Stop, { m with status := .Stop }) := by
  unfold evm_ref.step
  simp [hrun, core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq,
    alloc.vec.Vec.len, rust_primitives.sequence.seq_len, UScalar.le_equiv,
    Nat.not_le.mpr hpc, code_index _ _ hpc, hop]
  rfl

/-- At or beyond the end of code, the extracted step stops without fetching. -/
theorem reference_eof (m : Machine) (hrun : m.status = .Running)
    (hpc : m.code.val.length ≤ m.pc.val) :
    evm_ref.step m = ok (.Stop, {m with status := .Stop}) := by
  simp [evm_ref.step, hrun, core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq,
    alloc.vec.Vec.len, rust_primitives.sequence.seq_len, UScalar.le_equiv, hpc]

/-- Extracted JUMPDEST advances the PC and preserves the stack. Its
instruction-boundary validity is a separate obligation for jump targets. -/
theorem reference_jumpdest (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 91#u8)
    (pc' : Usize) (hnext : m.pc + 1#usize = ok pc') :
    evm_ref.step m = ok (Status.Running, { m with pc := pc' }) := by
  unfold evm_ref.step
  simp [hrun, core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq,
    alloc.vec.Vec.len, rust_primitives.sequence.seq_len, UScalar.le_equiv,
    Nat.not_le.mpr hpc, code_index _ _ hpc, hop]
  change Aeneas.Std.bind (m.pc + 1#usize)
    (fun i => ok (Status.Running, { m with pc := i, status := .Running })) = _
  rw [hnext, Aeneas.Std.bind_ok]

/-- Addition on a Rust PC succeeds whenever the sum fits in `usize`. -/
theorem pc_add (pc delta : Usize) (h : pc.val + delta.val ≤ Usize.max) :
    ∃ p : Usize, pc + delta = ok p ∧ p.val = pc.val + delta.val := by
  have hspec := Usize.add_bv_spec (x := pc) (y := delta) h
  have heq := UScalar.add_equiv pc delta
  cases hm : (pc + delta : RustM Usize).match with
  | ok p =>
    rw [hm] at heq
    exact ⟨p, RustM.match.isOk.mp hm, heq.2.1⟩
  | vis e k =>
    rw [RustM.match.isVis.mp hm] at hspec
    exact (WP.spec_vis e k |>.mp hspec).elim
  | div =>
    rw [RustM.match.isDiv.mp hm] at hspec
    exact (WP.spec_div.mp hspec).elim

/-- PUSH1 with a present immediate and storage for one more stack word. -/
theorem reference_push1 (m : Machine) (hrun : m.status = .Running)
    (hi : m.pc.val + 1 < m.code.val.length) (hop : m.code.val[m.pc.val] = 96#u8)
    (hspace : m.stack.val.length + 1 ≤ Usize.max) :
    ∃ (w : Array U8 32#usize) (p : Usize) (stk : Slice (Array U8 32#usize)),
      word_u8 m.code.val[m.pc.val + 1] = ok w ∧ p.val = m.pc.val + 2 ∧
      stk.val = m.stack.val ++ [w] ∧
      evm_ref.step m = ok (.Running, { m with pc := p, stack := stk }) := by
  have hlimit := m.code.property
  obtain ⟨i, hinc, hiv⟩ := pc_add m.pc 1#usize (by scalar_tac)
  obtain ⟨p, hadd, hpv⟩ := pc_add m.pc 2#usize (by scalar_tac)
  have hib : i.val < m.code.val.length := by scalar_tac
  have hiv' : i.val = m.pc.val + 1 := by simpa using hiv
  have hidx := code_index m.code i hib
  have hbyte : m.code.val[i.val] = m.code.val[m.pc.val + 1] := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hib, hiv', List.getElem?_eq_getElem hi]
  obtain ⟨w, hw⟩ : ∃ w, word_u8 m.code.val[m.pc.val + 1] = ok w := by
    unfold word_u8
    exact ⟨_, rfl⟩
  let stk := Slice.from (m.stack.val ++ [w]) (by simpa using hspace)
  have hpush : evm_ref.push m w = ok { m with stack := stk } := by
    simp [evm_ref.push, alloc.vec.Vec.push, rust_primitives.sequence.seq_push, hspace, stk]
    erw [Aeneas.Std.bind_ok]
  refine ⟨w, p, stk, hw, by simpa using hpv, Slice.from_val _ _, ?_⟩
  have hpc : m.pc.val < m.code.val.length := by omega
  unfold evm_ref.step
  simp [hrun, core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq,
    alloc.vec.Vec.len, rust_primitives.sequence.seq_len, UScalar.le_equiv,
    Nat.not_le.mpr hpc, code_index _ _ hpc, hop]
  change (do
    let idx ← m.pc + 1#usize
    if idx ≥ (Slice.len m.code) then ok (Status.Invalid, { m with status := .Invalid }) else
      let b ← alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
        (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT U8) m.code idx
      let w ← word_u8 b
      let t ← evm_ref.push m w
      let p ← t.pc + 2#usize
      ok (t.status, { t with pc := p })) = _
  simp [hinc, UScalar.le_equiv, Nat.not_le.mpr hib, hidx, hbyte, hw, hpush, hadd, hrun]

/-- PUSH0 with storage for one more stack word. -/
theorem reference_push0 (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 95#u8)
    (hspace : m.stack.val.length + 1 ≤ Usize.max) :
    ∃ (w : Array U8 32#usize) (p : Usize) (stk : Slice (Array U8 32#usize)),
      word_u8 0#u8 = ok w ∧ p.val = m.pc.val + 1 ∧
      stk.val = m.stack.val ++ [w] ∧
      evm_ref.step m = ok (.Running, { m with pc := p, stack := stk }) := by
  obtain ⟨p, hp, hpv⟩ := pc_add m.pc 1#usize (by scalar_tac)
  obtain ⟨w, hw⟩ : ∃ w, word_u8 0#u8 = ok w := by
    unfold word_u8
    exact ⟨_, rfl⟩
  let stk := Slice.from (m.stack.val ++ [w]) (by simpa using hspace)
  have hpush : evm_ref.push m w = ok { m with stack := stk } := by
    simp [evm_ref.push, alloc.vec.Vec.push, rust_primitives.sequence.seq_push, hspace, stk]
    erw [Aeneas.Std.bind_ok]
  refine ⟨w, p, stk, hw, by simpa using hpv, Slice.from_val _ _, ?_⟩
  unfold evm_ref.step
  simp [hrun, core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq,
    alloc.vec.Vec.len, rust_primitives.sequence.seq_len, UScalar.le_equiv,
    Nat.not_le.mpr hpc, code_index _ _ hpc, hop]
  change (do
    let a ← word_u8 0#u8
    let m1 ← evm_ref.push m a
    let i1 ← m1.pc + 1#usize
    ok (m1.status, {m1 with pc := i1})) = _
  simp [hw, hpush, hp, hrun]

/-- The four `U32` bytes reconstruct the value. -/
private theorem bytes_u32 (n : Nat) (hn : n < 2^32) :
    (n % 256 + 256 * ((n / 256) % 256 + 256 * ((n / 65536) % 256
      + 256 * ((n / 16777216) % 256 + 256 * 0)))) = n := by
  have h1 : 256 * (n / 256) + n % 256 = n := Nat.div_add_mod n 256
  have h2 : 256 * ((n / 256) / 256) + (n / 256) % 256 = n / 256 :=
    Nat.div_add_mod (n / 256) 256
  have h3 : 256 * (((n / 256) / 256) / 256) + ((n / 256) / 256) % 256 =
      (n / 256) / 256 := Nat.div_add_mod ((n / 256) / 256) 256
  have h4 : 256 * ((((n / 256) / 256) / 256) / 256) +
      (((n / 256) / 256) / 256) % 256 = (((n / 256) / 256) / 256) :=
    Nat.div_add_mod (((n / 256) / 256) / 256) 256
  have d2 : n / 65536 = (n / 256) / 256 := by omega
  have d3 : n / 16777216 = ((n / 256) / 256) / 256 := by omega
  rw [d2, d3]
  have hmod : (((n / 256) / 256) / 256) % 256 = ((n / 256) / 256) / 256 := by
    have : (((n / 256) / 256) / 256) < 256 := by omega
    exact Nat.mod_eq_of_lt this
  rw [hmod]
  omega

/-- The shifted byte values of a `U32`. -/
private theorem u32_bytes_eq (v : U32) :
    (v.bv.toNat % 256 + 256 * ((v.bv >>> 8).toNat % 256 + 256 *
      ((v.bv >>> 16).toNat % 256 + 256 * ((v.bv >>> 24).toNat % 256 + 256 * 0)))) =
      v.bv.toNat := by
  have hlt : v.bv.toNat < 2^32 := by
    have h := v.bv.isLt
    change v.bv.toNat < 2^UScalarTy.U32.numBits at h
    exact h
  have h8 : (v.bv >>> 8).toNat = v.bv.toNat / 256 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h16 : (v.bv >>> 16).toNat = v.bv.toNat / 65536 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h24 : (v.bv >>> 24).toNat = v.bv.toNat / 16777216 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [h8, h16, h24]
  exact bytes_u32 v.bv.toNat hlt

/-- Consecutive single-byte writes at the four trailing indices. -/
private theorem word_u32_val (v : U32) :
    ∃ w : AddReference.WordBytes, evm_ref.word_u32 v = ok w ∧
      AddReference.decode w = BitVec.ofNat 256 v.val := by
  let b24 : U8 := UScalar.cast .U8 (UScalar.mk (ty := .U32) (v.bv >>> 24))
  let b16 : U8 := UScalar.cast .U8 (UScalar.mk (ty := .U32) (v.bv >>> 16))
  let b8 : U8 := UScalar.cast .U8 (UScalar.mk (ty := .U32) (v.bv >>> 8))
  let b0 : U8 := UScalar.cast .U8 v
  let a0 : AddReference.WordBytes := Aeneas.Std.Array.make 32#usize
    [0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,
     0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,
     0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]
  let a1 := a0.set 28#usize b24
  let a2 := a1.set 29#usize b16
  let a3 := a2.set 30#usize b8
  let a4 := a3.set 31#usize b0
  have h24 : v >>> (24#i32) = ok (UScalar.mk (ty := .U32) (v.bv >>> 24)) := by
    change UScalar.shiftRight_IScalar v (24#i32) = _
    simp [UScalar.shiftRight_IScalar, UScalar.shiftRight]
  have h16 : v >>> (16#i32) = ok (UScalar.mk (ty := .U32) (v.bv >>> 16)) := by
    change UScalar.shiftRight_IScalar v (16#i32) = _
    simp [UScalar.shiftRight_IScalar, UScalar.shiftRight]
  have h8 : v >>> (8#i32) = ok (UScalar.mk (ty := .U32) (v.bv >>> 8)) := by
    change UScalar.shiftRight_IScalar v (8#i32) = _
    simp [UScalar.shiftRight_IScalar, UScalar.shiftRight]
  have h8w : evm_ref.word_u8 0#u8 = ok a0 := by
    unfold evm_ref.word_u8
    rfl
  have hupd : ∀ (out : AddReference.WordBytes) (i : Usize) (hi : i.val < 32) (d : U8),
      out.update i d = ok (out.set i d) := by
    intro out i hi d
    have ho : i.val < out.val.length := by rw [AddReference.size]; exact hi
    simp [Aeneas.Std.Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem ho]
  refine ⟨a4, ?_, ?_⟩
  · unfold evm_ref.word_u32
    rw [h8w]
    simp only [Aeneas.Std.bind_ok]
    rw [h24]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.lift]
    rw [hupd a0 28#usize (by decide) b24]
    simp only [Aeneas.Std.bind_ok]
    rw [h16]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.lift]
    rw [hupd a1 29#usize (by decide) b16]
    simp only [Aeneas.Std.bind_ok]
    rw [h8]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.lift]
    rw [hupd a2 30#usize (by decide) b8]
    simp only [Aeneas.Std.bind_ok]
    rw [hupd a3 31#usize (by decide) b0]
  · have hval : a4.val =
        [0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,
         0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,
         0#u8,0#u8,0#u8,0#u8, b24, b16, b8, b0] := by
      simp only [a4, a3, a2, a1, a0, Aeneas.Std.Array.set_val_eq,
        Aeneas.Std.Array.make_val]
      have h28 : (28#usize).val = 28 := by decide
      have h29 : (29#usize).val = 29 := by decide
      have h30 : (30#usize).val = 30 := by decide
      have h31 : (31#usize).val = 31 := by decide
      simp only [List.set, h28, h29, h30, h31]
    rw [AddReference.decode_value, AddReference.bytes, hval]
    have hsplit : (List.map U8.bv
        [0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,
         0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,
         0#u8,0#u8,0#u8,0#u8, b24, b16, b8, b0]).reverse =
        [b0.bv, b8.bv, b16.bv, b24.bv] ++ List.replicate 28 (0#8) := by
      simp [List.replicate_succ]
    rw [hsplit]
    have hvals : ThumbAdd.value ([b0.bv, b8.bv, b16.bv, b24.bv] ++ List.replicate 28 (0#8))
        = b0.bv.toNat + 256 * (b8.bv.toNat + 256 * (b16.bv.toNat + 256 *
            (b24.bv.toNat + 256 * ThumbAdd.value (List.replicate 28 (0#8))))) := rfl
    rw [hvals]
    have hzeros : ThumbAdd.value (List.replicate 28 (0#8)) = 0 := by
      simp [ThumbAdd.value]
    rw [hzeros, Nat.mul_zero]
    have hb0 : b0.bv.toNat = v.bv.toNat % 256 := by
      have h := UScalar.cast_val_eq .U8 v
      simpa [b0, UScalar.bv_toNat] using h
    have hb8 : b8.bv.toNat = (v.bv >>> 8).toNat % 256 := by
      have h := UScalar.cast_val_eq .U8 (UScalar.mk (ty := .U32) (v.bv >>> 8))
      simpa [b8, UScalar.bv_toNat] using h
    have hb16 : b16.bv.toNat = (v.bv >>> 16).toNat % 256 := by
      have h := UScalar.cast_val_eq .U8 (UScalar.mk (ty := .U32) (v.bv >>> 16))
      simpa [b16, UScalar.bv_toNat] using h
    have hb24 : b24.bv.toNat = (v.bv >>> 24).toNat % 256 := by
      have h := UScalar.cast_val_eq .U8 (UScalar.mk (ty := .U32) (v.bv >>> 24))
      simpa [b24, UScalar.bv_toNat] using h
    rw [hb0, hb8, hb16, hb24, u32_bytes_eq]
    rfl

/-- PC pushes the reference's own program counter (truncated to 32 bits by the
firmware's `evm_push_u32`) and advances by one. -/
theorem reference_pc_exact (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 88#u8)
    (hspace : m.stack.val.length + 1 ≤ Usize.max) :
    ∃ (w : AddReference.WordBytes) (p : Usize) (stk : Slice (Array U8 32#usize)),
      evm_ref.word_u32 (UScalar.cast .U32 m.pc) = ok w ∧
      AddReference.decode w = BitVec.ofNat 256 (m.pc.val % 2^32) ∧
      p.val = m.pc.val + 1 ∧ stk.val = m.stack.val ++ [w] ∧
      evm_ref.step m = ok (.Running, { m with pc := p, stack := stk }) := by
  obtain ⟨p, hp, hpv⟩ := pc_add m.pc 1#usize (by scalar_tac)
  obtain ⟨w, hw, hdec⟩ := word_u32_val (UScalar.cast .U32 m.pc)
  have hcast : (UScalar.cast .U32 m.pc).val = m.pc.val % 2^32 := by
    rw [UScalar.cast_val_eq]
    rfl
  let stk := Slice.from (m.stack.val ++ [w]) (by simpa using hspace)
  have hpush : evm_ref.push m w = ok { m with stack := stk } := by
    simp [evm_ref.push, alloc.vec.Vec.push, rust_primitives.sequence.seq_push, hspace, stk]
    erw [Aeneas.Std.bind_ok]
  refine ⟨w, p, stk, hw, by rw [hdec, hcast], by simpa using hpv, Slice.from_val _ _, ?_⟩
  unfold evm_ref.step
  simp [hrun, core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq,
    alloc.vec.Vec.len, rust_primitives.sequence.seq_len, UScalar.le_equiv,
    Nat.not_le.mpr hpc, code_index _ _ hpc, hop]
  change (do
    let i1 ← lift (UScalar.cast .U32 m.pc)
    let a ← evm_ref.word_u32 i1
    let m1 ← evm_ref.push m a
    let i2 ← m1.pc + 1#usize
    ok (m1.status, {m1 with pc := i2})) = _
  simp [Aeneas.Std.lift, hw, hpush, hp, hrun]

/-- General scalar subtraction when the subtrahend fits. -/
private theorem uscalar_sub_val {ty : UScalarTy} (a b : UScalar ty) (h : b.val ≤ a.val) :
    ∃ k : UScalar ty, a - b = ok k ∧ k.val = a.val - b.val := by
  have hlt : ¬ a.val < b.val := by omega
  refine ⟨UScalar.mk (ty := ty) (BitVec.ofNat _ (a.val - b.val)), ?_, ?_⟩
  · show UScalar.sub a b = _
    rw [UScalar.sub, ite_eq_right hlt]
  · show (BitVec.ofNat _ (a.val - b.val)).toNat = a.val - b.val
    rw [BitVec.toNat_ofNat]
    have hl := a.bv.isLt
    simp only [UScalar.bv_toNat] at hl
    exact Nat.mod_eq_of_lt (by omega)

/-- Mutable slice indexing at a valid position. -/
private theorem slice_index_mut_eq {α : Type} (s : Slice α) (i : Usize)
    (hi : i.val < s.val.length) :
    Slice.index_mut_usize s i = ok (s.val[i.val], Slice.set s i) := by
  simp only [Slice.index_mut_usize, Slice.index_usize, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hi]
  rw [Aeneas.Std.bind_tc_eq]
  simp only [Aeneas.Std.bind_ok]

/-- Index into a slice at a valid position. -/
private theorem slice_get {α : Type} (s : Slice α) (i : Usize) (hi : i.val < s.val.length) :
    core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get i s = ok (some s.val[i.val]) := by
  have hlt : i < Slice.len s := by
    have hsl : (Slice.len s).val = s.val.length := Slice.len_val s
    exact (UScalar.lt_equiv _ _).mpr (by rw [hsl]; exact hi)
  simp only [core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_index,
    Slice.index_usize]
  simp only [Aeneas.Std.bind_ok, hlt, ite_true]
  simp [List.getElem?_eq_getElem hi]

/-- Length of a `Vec` as a `RustM` result. -/
private theorem vec_len_ok {α : Type} (v : alloc.vec.Vec α) :
    ∃ u : Usize, alloc.vec.Vec.len v = ok u ∧ u.val = v.val.length := by
  refine ⟨Slice.len v, ?_, Slice.len_val v⟩
  rw [CoreModels.alloc.vec.Vec.len, CoreModels.rust_primitives.sequence.seq_len]

/-- `Vec` indexing through the slice view at a valid position. -/
private theorem vec_index_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT α) v i = ok v.val[i.val] := by
  simp only [alloc.vec.Vec.Insts.CoreOpsIndexIndex.index,
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref,
    alloc.vec.Vec.as_slice, rust_primitives.sequence.seq_to_slice]
  refine (Aeneas.Std.bind_ok v _).trans ?_
  unfold core.Slice.Insts.CoreOpsIndexIndex.index
  simp only [core.Usize.Insts.CoreSliceIndexSliceIndexSliceT]
  rw [slice_get v i hi]
  simp only [Aeneas.Std.bind_ok]

/-- `U8` subtraction when the subtrahend fits. -/
private theorem u8_sub_val (a b : U8) (h : b.val ≤ a.val) :
    ∃ i : U8, a - b = ok i ∧ i.val = a.val - b.val := by
  have hlt : ¬ a.val < b.val := by omega
  refine ⟨UScalar.mk (ty := .U8) (BitVec.ofNat 8 (a.val - b.val)), ?_, ?_⟩
  · show UScalar.sub a b = _
    rw [UScalar.sub, ite_eq_right hlt]
    rfl
  · show (BitVec.ofNat 8 (a.val - b.val)).toNat = a.val - b.val
    rw [BitVec.toNat_ofNat]
    have hl := a.bv.isLt
    simp only [UScalar.bv_toNat] at hl
    exact Nat.mod_eq_of_lt (by omega)

/-- CODESIZE pushes the reference's code length (truncated to 32 bits by the
firmware's `evm_push_u32`) and advances by one. -/
theorem reference_codesize_exact (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 56#u8)
    (hspace : m.stack.val.length + 1 ≤ Usize.max) :
    ∃ (w : AddReference.WordBytes) (p : Usize) (stk : Slice (Array U8 32#usize)) (u : Usize),
      alloc.vec.Vec.len m.code = ok u ∧
      u.val = m.code.val.length ∧
      evm_ref.word_u32 (UScalar.cast .U32 u) = ok w ∧
      AddReference.decode w = BitVec.ofNat 256 (m.code.val.length % 2^32) ∧
      p.val = m.pc.val + 1 ∧ stk.val = m.stack.val ++ [w] ∧
      evm_ref.step m = ok (.Running, { m with pc := p, stack := stk }) := by
  obtain ⟨u, hu, huv⟩ := vec_len_ok m.code
  obtain ⟨p, hp, hpv⟩ := pc_add m.pc 1#usize (by scalar_tac)
  let u32 : U32 := UScalar.cast .U32 u
  obtain ⟨w, hw, hdec⟩ := word_u32_val u32
  have hval : u32.val = m.code.val.length % 2^32 := by
    rw [UScalar.cast_val_eq, huv]
    rfl
  let stk := Slice.from (m.stack.val ++ [w]) (by simpa using hspace)
  have hpush : evm_ref.push m w = ok { m with stack := stk } := by
    simp [evm_ref.push, alloc.vec.Vec.push, rust_primitives.sequence.seq_push, hspace, stk]
    erw [Aeneas.Std.bind_ok]
  refine ⟨w, p, stk, u, hu, huv, hw, by rw [hdec, hval], by simpa using hpv,
    Slice.from_val _ _, ?_⟩
  have hlen : alloc.vec.Vec.len m.code = ok (Slice.len m.code) := by
    rw [CoreModels.alloc.vec.Vec.len, CoreModels.rust_primitives.sequence.seq_len]
  have huh : u = Slice.len m.code := RustM.ok_injective (hu.symm.trans hlen)
  unfold evm_ref.step
  simp [hrun, core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq,
    alloc.vec.Vec.len, rust_primitives.sequence.seq_len, UScalar.le_equiv,
    Nat.not_le.mpr hpc, code_index _ _ hpc, hop]
  change (do
    let i1 ← lift (UScalar.cast .U32 (Slice.len m.code))
    let a ← evm_ref.word_u32 i1
    let m1 ← evm_ref.push m a
    let i2 ← m1.pc + 1#usize
    ok (m1.status, {m1 with pc := i2})) = _
  rw [show UScalar.cast .U32 (Slice.len m.code) = u32 from by
    rw [← huh]]
  simp [Aeneas.Std.lift, hw, hpush, hp, hrun]

/-- `dup` on a short stack reports `Underflow` and leaves the PC. -/
theorem dup_underflow (m : Machine) (op : U8) (hlo : 128 ≤ op.val) (hhi : op.val ≤ 143)
    (hshort : m.stack.val.length < op.val - 127) :
    evm_ref.dup m op = ok { m with status := .Underflow } := by
  obtain ⟨i, hi, hiv⟩ := u8_sub_val op 127#u8 (by
    have h127 : (127#u8 : U8).val = 127 := by decide
    omega)
  have h127v : (127#u8 : U8).val = 127 := by decide
  have hn : (UScalar.cast .Usize i).val = op.val - 127 := by
    rw [U8.cast_Usize_val_eq, hiv, h127v]
  obtain ⟨u, hu, huv⟩ := vec_len_ok m.stack
  unfold evm_ref.dup
  rw [hi]
  simp only [Aeneas.Std.bind_ok, Aeneas.Std.lift]
  rw [hu]
  simp only [Aeneas.Std.bind_ok]
  have hcmp : u < UScalar.cast .Usize i := (UScalar.lt_equiv _ _).mpr (by omega)
  rw [ite_eq_left hcmp]

/-- `dup` on a stack with at least `op - 127` words duplicates the indexed word
and advances the PC. -/
theorem dup_success (m : Machine) (op : U8) (hlo : 128 ≤ op.val) (hhi : op.val ≤ 143)
    (hpc : m.pc.val < m.code.val.length)
    (hspace : m.stack.val.length + 1 ≤ Usize.max)
    (hlen_ok : op.val - 127 ≤ m.stack.val.length) :
    ∃ (stk : alloc.vec.Vec (Array U8 32#usize)) (p : Usize),
      stk.val = m.stack.val ++ [m.stack.val[m.stack.val.length - (op.val - 127)]'(by omega)] ∧
      p.val = m.pc.val + 1 ∧
      evm_ref.dup m op = ok { m with stack := stk, pc := p } := by
  obtain ⟨i, hi, hiv⟩ := u8_sub_val op 127#u8 (by
    have h127 : (127#u8 : U8).val = 127 := by decide
    omega)
  have h127v : (127#u8 : U8).val = 127 := by decide
  have hn : (UScalar.cast .Usize i).val = op.val - 127 := by
    rw [U8.cast_Usize_val_eq, hiv, h127v]
  obtain ⟨u, hu, huv⟩ := vec_len_ok m.stack
  have hcmp : ¬ u < UScalar.cast .Usize i := by
    intro h
    have h2 : u.val < (UScalar.cast .Usize i).val := (UScalar.lt_equiv _ _).mp h
    omega
  have hle : ¬ u.val < (UScalar.cast .Usize i).val := by omega
  have hsub : ∃ k : Usize, u - UScalar.cast .Usize i = ok k ∧
      k.val = u.val - (UScalar.cast .Usize i).val := by
    refine ⟨⟨BitVec.ofNat _ (u.val - (UScalar.cast .Usize i).val)⟩, ?_, ?_⟩
    · show UScalar.sub u (UScalar.cast .Usize i) = _
      rw [UScalar.sub, ite_eq_right hle]
    · show (BitVec.ofNat _ (u.val - (UScalar.cast .Usize i).val)).toNat = _
      rw [BitVec.toNat_ofNat]
      have hlt : u.val - (UScalar.cast .Usize i).val < 2^UScalarTy.Usize.numBits := by
        have hl := u.bv.isLt
        rw [UScalar.bv_toNat] at hl
        have hlt2 : u.val - (UScalar.cast .Usize i).val ≤ u.val := Nat.sub_le _ _
        have hcast : 0 < (UScalar.cast .Usize i).val := by omega
        exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hl
      exact Nat.mod_eq_of_lt hlt
  obtain ⟨k, hk, hkv⟩ := hsub
  have hklt : k.val < m.stack.val.length := by omega
  have hcl := m.code.property
  obtain ⟨p, hp, hpv⟩ := pc_add m.pc 1#usize (by scalar_tac)
  let w := m.stack.val[k.val]'hklt
  let stk : alloc.vec.Vec (Array U8 32#usize) :=
    Slice.from (m.stack.val ++ [w]) (by simpa using hspace)
  have hpush : evm_ref.push m w = ok { m with stack := stk } := by
    simp [evm_ref.push, alloc.vec.Vec.push, rust_primitives.sequence.seq_push, hspace, stk]
    erw [Aeneas.Std.bind_ok]
  unfold evm_ref.dup
  rw [hi]
  simp only [Aeneas.Std.bind_ok, Aeneas.Std.lift]
  rw [hu]
  simp only [Aeneas.Std.bind_ok]
  rw [ite_eq_right hcmp]
  have hkval : k.val = m.stack.val.length - (op.val - 127) := by omega
  have hwer : w = m.stack.val[m.stack.val.length - (op.val - 127)]'(by omega) := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hklt, ← List.getElem?_eq_getElem (by omega : _ < m.stack.val.length)]
    rw [hkval]
  refine ⟨stk, p, ?_, by simpa using hpv, ?_⟩
  · simp [stk, hwer]
  · show (do
      let i1 ← u - UScalar.cast .Usize i
      let a ← alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
        (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT (Array U8 32#usize)) m.stack i1
      let m1 ← evm_ref.push m a
      let i2 ← m1.pc + 1#usize
      ok { m1 with pc := i2 }) = _
    rw [hk]
    refine (Aeneas.Std.bind_ok k (fun i1 =>
      do
        let a ← alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
          (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT (Array U8 32#usize)) m.stack i1
        let m1 ← evm_ref.push m a
        let i2 ← m1.pc + 1#usize
        ok { m1 with pc := i2 })).trans ?_
    rw [vec_index_ok m.stack k hklt]
    refine (Aeneas.Std.bind_ok (m.stack.val[k.val]'hklt) (fun a =>
      do
        let m1 ← evm_ref.push m a
        let i2 ← m1.pc + 1#usize
        ok { m1 with pc := i2 })).trans ?_
    have hww : (m.stack.val[k.val]'hklt) = w := rfl
    rw [hww, hpush]
    refine (Aeneas.Std.bind_ok { m with stack := stk } (fun m1 =>
      do
        let i2 ← m1.pc + 1#usize
        ok { m1 with pc := i2 })).trans ?_
    rw [hp]
    rw [Aeneas.Std.bind_ok]

/-- Mutable `Vec` indexing through the slice view at a valid position. -/
private theorem vec_index_mut_ok (v : alloc.vec.Vec (Array U8 32#usize)) (i : Usize)
    (hi : i.val < v.val.length) :
    ∃ (back : Array U8 32#usize → alloc.vec.Vec (Array U8 32#usize)),
      alloc.vec.Vec.Insts.CoreOpsIndexIndexMut.index_mut
        (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT (Array U8 32#usize)) v i =
        ok (v.val[i.val], back) ∧
      ∀ y, (back y).val = v.val.set i.val y := by
  have h : alloc.vec.Vec.Insts.CoreOpsIndexIndexMut.index_mut
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT (Array U8 32#usize)) v i =
      ok (v.val[i.val], fun t1 => Slice.set v i t1) := by
    simp only [alloc.vec.Vec.Insts.CoreOpsIndexIndexMut.index_mut,
      rust_primitives.sequence.seq_to_slice_mut]
    change Std.bind (ok ((v, fun (s' : Slice (Array U8 32#usize)) => s') :
        alloc.vec.Vec (Array U8 32#usize) ×
          (Slice (Array U8 32#usize) → alloc.vec.Vec (Array U8 32#usize))))
      (fun p => Std.bind (core.Slice.Insts.CoreOpsIndexIndexMut.index_mut
        (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT (Array U8 32#usize)) p.1 i)
        (fun q => ok (q.1, fun t1 => p.2 (q.2 t1)))) = _
    rw [Aeneas.Std.bind_ok]
    dsimp only
    simp only [core.Slice.Insts.CoreOpsIndexIndexMut.index_mut,
      core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get_unchecked_mut,
      rust_primitives.slice.slice_index_mut, slice_index_mut_eq v i hi]
    simp only [Aeneas.Std.bind_ok]
    rfl
  refine ⟨fun t1 => Slice.set v i t1, h, ?_⟩
  intro y
  simp only [Slice.set, Slice.setAtNat, Slice.from_val]

/-- `swap` on a short stack reports `Underflow` and leaves the PC. -/
theorem swap_underflow (m : Machine) (op : U8) (hlo : 144 ≤ op.val) (hhi : op.val ≤ 159)
    (hshort : m.stack.val.length < op.val - 143 + 1) :
    evm_ref.swap m op = ok { m with status := .Underflow } := by
  obtain ⟨i, hi, hiv⟩ := u8_sub_val op 143#u8 (by
    have h143 : (143#u8 : U8).val = 143 := by decide
    omega)
  have h143v : (143#u8 : U8).val = 143 := by decide
  have hn : (UScalar.cast .Usize i).val = op.val - 143 := by
    rw [U8.cast_Usize_val_eq, hiv, h143v]
  obtain ⟨u, hu, huv⟩ := vec_len_ok m.stack
  unfold evm_ref.swap
  rw [hi]
  simp only [Aeneas.Std.bind_ok, Aeneas.Std.lift]
  rw [hu]
  simp only [Aeneas.Std.bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := pc_add (UScalar.cast .Usize i) 1#usize (by scalar_tac)
  rw [hi1]
  simp only [Aeneas.Std.bind_ok]
  have hlt : u < i1 := (UScalar.lt_equiv _ _).mpr (by
    have hu : u.val = m.stack.val.length := huv
    have hc : (1#usize : Usize).val = 1 := by decide
    have hn' : (UScalar.cast .Usize i).val = op.val - 143 := hn
    omega)
  rw [ite_eq_left hlt]

theorem swap_success (m : Machine) (op : U8) (hlo : 144 ≤ op.val) (hhi : op.val ≤ 159)
    (hpc : m.pc.val < m.code.val.length)
    (hspace : m.stack.val.length + 1 ≤ Usize.max)
    (hlen_ok : op.val - 143 + 1 ≤ m.stack.val.length) :
    ∃ (stk : alloc.vec.Vec (Array U8 32#usize)) (p : Usize),
      p.val = m.pc.val + 1 ∧
      stk.val =
        (m.stack.val.set (m.stack.val.length - 1)
          (m.stack.val[m.stack.val.length - 1 - (op.val - 143)]'(by omega))).set
          (m.stack.val.length - 1 - (op.val - 143))
          (m.stack.val[m.stack.val.length - 1]'(by omega)) ∧
      evm_ref.swap m op = ok { m with stack := stk, pc := p } := by
  have h143 : ((143#u8 : U8).val) = 143 := by decide
  obtain ⟨i, hi, hiv⟩ := u8_sub_val op 143#u8 (by omega)
  have h143v : ((143#u8 : U8).val) = 143 := h143
  have hn : (UScalar.cast .Usize i).val = op.val - 143 := by
    rw [U8.cast_Usize_val_eq, hiv, h143v]
  obtain ⟨u, hu, huv⟩ := vec_len_ok m.stack
  have h1 : 1 ≤ u.val := by omega
  have hu1 : ((1#usize : Usize).val) = 1 := by decide
  obtain ⟨i2, hi2, hi2v⟩ := uscalar_sub_val u 1#usize (by omega)
  have hi2val : i2.val = m.stack.val.length - 1 := by
    rw [hi2v]; simp [huv]
  have hi2lt : i2.val < m.stack.val.length := by omega
  obtain ⟨i1, hi1, hi1v⟩ := pc_add (UScalar.cast .Usize i) 1#usize (by scalar_tac)
  have hnotlt : ¬ u < i1 := by
    intro hh
    have h2 := (UScalar.lt_equiv _ _).mp hh
    have h1v2 : ((1#usize : Usize).val) = 1 := hu1
    have hn' : (UScalar.cast .Usize i).val = op.val - 143 := hn
    omega
  have htop : alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT (Array U8 32#usize)) m.stack i2 =
      ok m.stack.val[i2.val] := vec_index_ok m.stack i2 hi2lt
  obtain ⟨i3, hi3, hi3v⟩ := uscalar_sub_val i2 (UScalar.cast .Usize i) (by
    rw [hn, hi2val]; omega)
  have hi3lt : i3.val < m.stack.val.length := by
    rw [hi3v, hn, hi2val]; omega
  have hother : alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT (Array U8 32#usize)) m.stack i3 =
      ok m.stack.val[i3.val] := vec_index_ok m.stack i3 hi3lt
  obtain ⟨back, hback, hbackv⟩ := vec_index_mut_ok m.stack i2 hi2lt
  -- v = back other; then index_mut v i3
  let vstack : alloc.vec.Vec (Array U8 32#usize) :=
    Slice.from (m.stack.val.set i2.val (m.stack.val[i3.val])) (by
      have := m.stack.property
      rw [List.length_set]; exact this)
  have hv : back m.stack.val[i3.val] = vstack := by
    apply Slice.ext
    simp only [vstack, Slice.from_val]
    rw [hbackv]
  have hvval : vstack.val = m.stack.val.set i2.val (m.stack.val[i3.val]) := by
    simp [vstack]
  have hi3lt' : i3.val < vstack.val.length := by
    rw [hvval, List.length_set]; exact hi3lt
  obtain ⟨back2, hback2, hback2v⟩ := vec_index_mut_ok vstack i3 hi3lt'
  have htop' : alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT (Array U8 32#usize)) vstack i3 =
      ok vstack.val[i3.val] := vec_index_ok vstack i3 hi3lt'
  -- final stack value
  let stk2 : alloc.vec.Vec (Array U8 32#usize) :=
    Slice.from (vstack.val.set i3.val (m.stack.val[i2.val])) (by
      have := vstack.property
      rw [List.length_set]; exact this)
  have hfin : back2 m.stack.val[i2.val] = stk2 := by
    apply Slice.ext
    simp only [stk2, Slice.from_val]
    rw [hback2v]
  obtain ⟨p, hp, hpv⟩ := pc_add m.pc 1#usize (by
    have := m.code.property; scalar_tac)
  refine ⟨stk2, p, by simp [hpv], ?_, ?_⟩
  · -- stk2.val shape
    have hshape : stk2.val =
        (m.stack.val.set i2.val (m.stack.val[i3.val])).set i3.val (m.stack.val[i2.val]) := by
      simp [stk2, vstack, Slice.from_val]
    rw [hshape]
    have hi2v' : i2.val = m.stack.val.length - 1 := hi2val
    have hi3v' : i3.val = m.stack.val.length - 1 - (op.val - 143) := by
      rw [hi3v, hn, hi2val]
    simp only [hi2v', hi3v']
  · simp only [evm_ref.swap]
    rw [hi]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.lift]
    rw [hu]
    simp only [Aeneas.Std.bind_ok]
    rw [hi1]
    simp only [Aeneas.Std.bind_ok]
    rw [ite_eq_right hnotlt]
    rw [hi2]
    simp only [Aeneas.Std.bind_ok]
    rw [htop]
    simp only [Aeneas.Std.bind_ok]
    rw [hi3]
    simp only [Aeneas.Std.bind_ok]
    rw [hother]
    simp only [Aeneas.Std.bind_ok]
    simp only [hback, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair,
      hv, hback2, hfin, hp]

/-- Unfold `step` to the `dup` call for a `DUPn` opcode byte. -/
theorem dup_body (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (op : U8) (hop : m.code.val[m.pc.val] = op)
    (hlo : 128 ≤ op.val) (hhi : op.val ≤ 143) :
    evm_ref.step m = (do
      let m1 ← evm_ref.dup m op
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
    | (rw [ite_eq_left hlo, ite_eq_left hhi])

/-- A `DUPn` on a short stack underflows. -/
theorem reference_dup_underflow (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (op : U8) (hop : m.code.val[m.pc.val] = op)
    (hlo : 128 ≤ op.val) (hhi : op.val ≤ 143)
    (hshort : m.stack.val.length < op.val - 127) :
    evm_ref.step m = ok (.Underflow, { m with status := .Underflow }) := by
  rw [dup_body m hrun hpc op hop hlo hhi, dup_underflow m op hlo hhi hshort]
  simp only [Aeneas.Std.bind_ok]

/-- A `DUPn` with enough stack duplicates the indexed word and advances. -/
theorem reference_dup_exact (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (op : U8) (hop : m.code.val[m.pc.val] = op)
    (hlo : 128 ≤ op.val) (hhi : op.val ≤ 143)
    (hspace : m.stack.val.length + 1 ≤ Usize.max)
    (hlen_ok : op.val - 127 ≤ m.stack.val.length) :
    ∃ (p : Usize) (stk : alloc.vec.Vec (Array U8 32#usize)),
      p.val = m.pc.val + 1 ∧
      stk.val = m.stack.val ++ [m.stack.val[m.stack.val.length - (op.val - 127)]'(by omega)] ∧
      evm_ref.step m = ok (.Running, { m with pc := p, stack := stk }) := by
  obtain ⟨stk, p, hstk, hp, hstep⟩ := dup_success m op hlo hhi hpc hspace hlen_ok
  refine ⟨p, stk, hp, hstk, ?_⟩
  rw [dup_body m hrun hpc op hop hlo hhi, hstep]
  simp only [Aeneas.Std.bind_ok]
  rw [hrun]

/-- Unfold `step` to the `swap` call for a `SWAPn` opcode byte. -/
theorem swap_body (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (op : U8) (hop : m.code.val[m.pc.val] = op)
    (hlo : 144 ≤ op.val) (hhi : op.val ≤ 159) :
    evm_ref.step m = (do
      let m1 ← evm_ref.swap m op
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
    | (rw [ite_eq_left (show (128 : Nat) ≤ op.val by omega),
           ite_eq_right (show ¬ ((143 : Nat) ≥ op.val) by omega),
           ite_eq_left (show (144 : Nat) ≤ op.val by omega),
           ite_eq_left (show op.val ≤ (159 : Nat) by omega)])

/-- A `SWAPn` on a short stack underflows. -/
theorem reference_swap_underflow (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (op : U8) (hop : m.code.val[m.pc.val] = op)
    (hlo : 144 ≤ op.val) (hhi : op.val ≤ 159)
    (hshort : m.stack.val.length < op.val - 143 + 1) :
    evm_ref.step m = ok (.Underflow, { m with status := .Underflow }) := by
  rw [swap_body m hrun hpc op hop hlo hhi, swap_underflow m op hlo hhi hshort]
  simp only [Aeneas.Std.bind_ok]

/-- A `SWAPn` with enough stack exchanges the top word with the `n`-th word
below it and advances. -/
theorem reference_swap_exact (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (op : U8) (hop : m.code.val[m.pc.val] = op)
    (hlo : 144 ≤ op.val) (hhi : op.val ≤ 159)
    (hspace : m.stack.val.length + 1 ≤ Usize.max)
    (hlen_ok : op.val - 143 + 1 ≤ m.stack.val.length) :
    ∃ (p : Usize) (stk : alloc.vec.Vec (Array U8 32#usize)),
      p.val = m.pc.val + 1 ∧
      stk.val =
        (m.stack.val.set (m.stack.val.length - 1)
          (m.stack.val[m.stack.val.length - 1 - (op.val - 143)]'(by omega))).set
          (m.stack.val.length - 1 - (op.val - 143))
          (m.stack.val[m.stack.val.length - 1]'(by omega)) ∧
      evm_ref.step m = ok (.Running, { m with pc := p, stack := stk }) := by
  obtain ⟨stk, p, hp, hstk, hstep⟩ := swap_success m op hlo hhi hpc hspace hlen_ok
  refine ⟨p, stk, hp, hstk, ?_⟩
  rw [swap_body m hrun hpc op hop hlo hhi, hstep]
  simp only [Aeneas.Std.bind_ok]
  rw [hrun]

/-- A PUSH1 on the last byte rejects rather than padding the immediate. -/
theorem reference_truncated_push1 (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hlast : m.pc.val + 1 = m.code.val.length)
    (hop : m.code.val[m.pc.val] = 96#u8) :
    evm_ref.step m = ok (.Invalid, {m with status := .Invalid}) := by
  have hlimit := m.code.property
  obtain ⟨i, hi, hiv⟩ := pc_add m.pc 1#usize (by scalar_tac)
  have hb : m.code.val.length ≤ i.val := by scalar_tac
  unfold evm_ref.step
  simp [hrun, core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq,
    alloc.vec.Vec.len, rust_primitives.sequence.seq_len, UScalar.le_equiv,
    Nat.not_le.mpr hpc, code_index _ _ hpc, hop]
  change (do
    let idx ← m.pc + 1#usize
    if idx ≥ Slice.len m.code then ok (Status.Invalid, {m with status := .Invalid}) else
      let b ← alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
        (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT U8) m.code idx
      let w ← word_u8 b
      let t ← evm_ref.push m w
      let p ← t.pc + 2#usize
      ok (t.status, {t with pc := p})) = _
  simp [hi, UScalar.le_equiv, hb]

private theorem pop_last (m : Machine) (pre : List AddReference.WordBytes)
    (w : AddReference.WordBytes) (hs : m.stack.val = pre ++ [w]) :
    ∃ stk : alloc.vec.Vec AddReference.WordBytes, stk.val = pre ∧
      evm_ref.pop m = ok (.Ok w, { m with stack := stk }) := by
  let n := Slice.len m.stack
  have hn : n.val = pre.length + 1 := by simp [n, hs]
  have hd : ¬ n.val < (1#usize).val := by change ¬ n.val < 1; omega
  let i : Usize := ⟨BitVec.ofNat _ (n.val - 1)⟩
  have hi : (n - 1#usize : RustM Usize) = ok i := by
    change UScalar.sub n 1#usize = _
    rw [UScalar.sub, ite_eq_right hd]
    rfl
  have hiv : i.val = pre.length := by
    change (BitVec.ofNat UScalarTy.Usize.numBits (n.val - 1)).toNat = pre.length
    have hnlt : n.val < 2^UScalarTy.Usize.numBits := n.bv.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) hnlt)]
    omega
  have hib : i.val < m.stack.val.length := by simp [hiv, hs]
  have hl : pre.length ≤ Usize.max := by
    have := m.stack.property
    simp [hs] at this
    omega
  let stk : alloc.vec.Vec AddReference.WordBytes := Slice.from pre hl
  have hrest : m.stack.val.take i.val ++ m.stack.val.drop (i.val + 1) = pre := by
    rw [hiv, hs, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    simp
  have hlast : m.stack.val[i.val] = w := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hib, hiv, hs, List.getElem?_append_right (Nat.le_refl _)]
    simp
  have hrem : rust_primitives.sequence.seq_remove m.stack i = ok (w, stk) := by
    simp [rust_primitives.sequence.seq_remove, hib, hlast, stk, hrest]
  refine ⟨stk, Slice.from_val _ _, ?_⟩
  have hpos : 0 < m.stack.val.length := by simp [hs]
  have hi' : (Slice.len m.stack - 1#usize : RustM Usize) = ok i := hi
  simp [evm_ref.pop, alloc.vec.Vec.pop, rust_primitives.sequence.seq_len, hpos,
    hi', hrem, core.option.Option.ok_or]


private def binaryBody (op : AddReference.WordBytes → AddReference.WordBytes → RustM AddReference.WordBytes)
    (m : Machine) : RustM (Status × Machine) := do
  let (r, m₁) ← evm_ref.pop m
  let (r', m₂) ← evm_ref.pop m₁
  match r with
  | .Ok a =>
    match r' with
    | .Ok b => do
      let w ← op b a
      let t ← evm_ref.push m₂ w
      let p ← t.pc + 1#usize
      ok (t.status, { t with pc := p })
    | .Err _ => ok (.Underflow, {m₂ with status := .Underflow})
  | .Err _ => ok (.Underflow, {m₂ with status := .Underflow})

private theorem binary_success (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length)
    (op : AddReference.WordBytes → AddReference.WordBytes → RustM AddReference.WordBytes)
    (hbody : evm_ref.step m = binaryBody op m)
    (pre : List AddReference.WordBytes) (second top w : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) (hw : op second top = ok w) :
    ∃ p : Usize, ∃ stk : alloc.vec.Vec AddReference.WordBytes,
      p.val = m.pc.val + 1 ∧ stk.val = pre ++ [w] ∧
      evm_ref.step m = ok (.Running, { m with pc := p, stack := stk }) := by
  obtain ⟨st₁, hst₁, hpop₁⟩ := pop_last m (pre ++ [second]) top hs
  obtain ⟨st₂, hst₂, hpop₂⟩ := pop_last {m with stack := st₁} pre second hst₁
  have hlim := m.code.property
  obtain ⟨p, hp, hpv⟩ := pc_add m.pc 1#usize (by scalar_tac)
  have hcap : pre.length + 1 ≤ Usize.max := by
    have hm := m.stack.property
    simp [hs] at hm
    omega
  let stk : alloc.vec.Vec AddReference.WordBytes := Slice.from (pre ++ [w]) (by simpa using hcap)
  have hpush : evm_ref.push { m with stack := st₂ } w = ok { m with stack := stk } := by
    simp [evm_ref.push, alloc.vec.Vec.push, rust_primitives.sequence.seq_push, hst₂, hcap, stk]
    erw [Aeneas.Std.bind_ok]
  refine ⟨p, stk, by simpa using hpv, Slice.from_val _ _, ?_⟩
  simp only [hrun] at hpop₂ hpush
  rw [hbody]
  simp [binaryBody, hpop₁, hpop₂, hw, hpush, hp, hrun]

/-- ADD with two operands replaces the stack suffix and advances one byte. -/
theorem reference_add_exact (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 1#u8)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) :
    ∃ p : Usize, ∃ stk : alloc.vec.Vec AddReference.WordBytes, ∃ w : AddReference.WordBytes,
      p.val = m.pc.val + 1 ∧ stk.val = pre ++ [w] ∧
      AddReference.decode w = AddReference.decode second + AddReference.decode top ∧
      evm_ref.wrapping_add second top = ok w ∧
      evm_ref.step m = ok (.Running, { m with pc := p, stack := stk }) := by
  have hbody : evm_ref.step m = binaryBody evm_ref.wrapping_add m := by
    simp [evm_ref.step, hrun, core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq,
      alloc.vec.Vec.len, rust_primitives.sequence.seq_len, UScalar.le_equiv,
      Nat.not_le.mpr hpc, code_index _ _ hpc, hop]
    rfl
  obtain ⟨w, hw, hv⟩ := AddReference.wrapping_add_word second top
  obtain ⟨p, stk, hp, hstk, hstep⟩ := binary_success m hrun hpc _ hbody pre second top w hs hw
  exact ⟨p, stk, w, hp, hstk, hv, hw, hstep⟩

/-- MUL with two operands replaces the stack suffix and advances one byte. -/
theorem reference_mul_exact (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 2#u8)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) :
    ∃ p : Usize, ∃ stk : alloc.vec.Vec AddReference.WordBytes, ∃ w : AddReference.WordBytes,
      p.val = m.pc.val + 1 ∧ stk.val = pre ++ [w] ∧
      AddReference.decode w = AddReference.decode second * AddReference.decode top ∧
      evm_ref.wrapping_mul second top = ok w ∧
      evm_ref.step m = ok (.Running, { m with pc := p, stack := stk }) := by
  have hbody : evm_ref.step m = binaryBody evm_ref.wrapping_mul m := by
    simp [evm_ref.step, hrun, core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq,
      alloc.vec.Vec.len, rust_primitives.sequence.seq_len, UScalar.le_equiv,
      Nat.not_le.mpr hpc, code_index _ _ hpc, hop]
    rfl
  obtain ⟨w, hw, hv⟩ := MulReference.wrapping_mul_word second top
  obtain ⟨p, stk, hp, hstk, hstep⟩ := binary_success m hrun hpc _ hbody pre second top w hs hw
  exact ⟨p, stk, w, hp, hstk, hv, hw, hstep⟩

/-- SUB with two operands replaces the stack suffix and advances one byte. -/
theorem reference_sub_exact (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 3#u8)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) :
    ∃ p : Usize, ∃ stk : alloc.vec.Vec AddReference.WordBytes, ∃ w : AddReference.WordBytes,
      p.val = m.pc.val + 1 ∧ stk.val = pre ++ [w] ∧
      AddReference.decode w = AddReference.decode top - AddReference.decode second ∧
      evm_ref.wrapping_sub top second = ok w ∧
      evm_ref.step m = ok (.Running, { m with pc := p, stack := stk }) := by
  have hbody : evm_ref.step m = binaryBody (fun a b => evm_ref.wrapping_sub b a) m := by
    simp [evm_ref.step, hrun, core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq,
      alloc.vec.Vec.len, rust_primitives.sequence.seq_len, UScalar.le_equiv,
      Nat.not_le.mpr hpc, code_index _ _ hpc, hop, binaryBody]
    rfl
  obtain ⟨w, hw, hv⟩ := ThumbSub.wrapping_sub_word top second
  obtain ⟨p, stk, hp, hstk, hstep⟩ := binary_success m hrun hpc _ hbody pre second top w hs hw
  exact ⟨p, stk, w, hp, hstk, hv, hw, hstep⟩

/-- The extracted all-ones constant evaluates to a concrete byte array.
This is the complement mask used by the NOT opcode. -/
theorem ones_value : evm_ref.ONES = ok (Aeneas.Std.Array.repeat 32#usize 255#u8) := by
  unfold evm_ref.ONES
  exact MulReference.repeat_byte 32#usize 255#u8

/-- The extracted all-ones word decodes to `BitVec.allOnes 256`. -/
theorem ones_decode :
    AddReference.decode (Aeneas.Std.Array.repeat 32#usize 255#u8) = BitVec.allOnes 256 := by
  rw [AddReference.decode_value]
  simp [AddReference.bytes, Aeneas.Std.Array.repeat, ThumbAdd.value, BitVec.allOnes]

/-- XOR with the all-ones word is bitwise complement. -/
theorem xor_allOnes (a : BitVec 256) : a ^^^ BitVec.allOnes 256 = ~~~a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_not]
  rw [decide_eq_true hi]
  cases a.getLsbD i <;> rfl

private theorem value_byte (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length) :
    ThumbAdd.value bs / 256^i % 256 = bs[i].toNat := by
  let xs := bs.take i
  let ys := bs.drop (i + 1)
  have he : bs = xs ++ bs[i] :: ys := by
    have ht : bs.take (i + 1) = bs.take i ++ [bs[i]] := List.take_succ_eq_append_getElem hi
    have hd : bs = bs.take (i + 1) ++ bs.drop (i + 1) := (List.take_append_drop (i + 1) bs).symm
    rw [ht, List.append_assoc] at hd
    exact hd
  have hx : xs.length = i := by simp [xs]; omega
  have hy : ys.length = bs.length - i - 1 := by simp [ys]; omega
  have hv : ThumbAdd.value (bs[i] :: ys) = bs[i].toNat + 256 * ThumbAdd.value ys := by
    simp [ThumbAdd.value]
  have hlen : (bs[i] :: ys).length = bs.length - i := by simp [hy]; omega
  have hvlt : ThumbAdd.value (bs[i] :: ys) < 256^(bs.length - i) := by
    have hlt := ThumbMul.value_lt (bs[i] :: ys)
    rw [hlen] at hlt
    exact hlt
  have hval : ThumbAdd.value bs = ThumbAdd.value xs + 256^i * ThumbAdd.value (bs[i] :: ys) := by
    conv_lhs => rw [he]
    rw [ThumbMul.value_append, hx]
  have hxlt : ThumbAdd.value xs < 256^i := by simpa [hx] using ThumbMul.value_lt xs
  have hsmall : ThumbAdd.value xs / 256^i = 0 := Nat.div_eq_of_lt hxlt
  have hmod : ThumbAdd.value (bs[i] :: ys) % 256 = bs[i].toNat := by
    rw [hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bs[i].isLt]
  rw [hval]
  have hp : 0 < 256^i := Nat.pow_pos (by decide)
  rw [Nat.add_mul_div_left _ _ hp, hsmall, Nat.zero_add, hmod]

/-- The model's shift-and-mask operation selects the same big-endian byte as
the extracted reference's direct array index. -/theorem decode_byte_value (a : AddReference.WordBytes) (i : Nat) (hi : i < 32) :
    (AddReference.decode a).toNat >>> (8 * (31 - i)) % 256 =
      a.val[i]'(by rw [AddReference.size]; exact hi) := by
  have hlen : (AddReference.bytes a).reverse.length = 32 := by simp [AddReference.bytes]
  have hlt := ThumbMul.value_lt (AddReference.bytes a).reverse
  rw [hlen] at hlt
  have hpow : 256^32 = 2^256 := by norm_num
  rw [hpow] at hlt
  have hvalue : (AddReference.decode a).toNat = ThumbAdd.value (AddReference.bytes a).reverse := by
    rw [AddReference.decode_value]
    exact Nat.mod_eq_of_lt hlt
  rw [hvalue, Nat.shiftRight_eq_div_pow]
  rw [show 2^(8 * (31 - i)) = 256^(31-i) by rw [show 256 = 2^8 by norm_num, ← Nat.pow_mul]]
  rw [value_byte (AddReference.bytes a).reverse (31-i) (by simp [AddReference.bytes]; omega)]
  rw [List.getElem_reverse]
  have hidx : (AddReference.bytes a).length - 1 - (31-i) = i := by
    simp [AddReference.bytes]
    omega
  simp only [hidx]
  simp [AddReference.bytes]

private theorem value_zero_iff (bs : List (BitVec 8)) :
    ThumbAdd.value bs = 0 ↔ ∀ b ∈ bs, b = 0 := by
  induction bs with
  | nil => simp [ThumbAdd.value]
  | cons b bs ih =>
    have he : ThumbAdd.value (b :: bs) = 0 ↔ b.toNat = 0 ∧ ThumbAdd.value bs = 0 := by
      simp only [ThumbAdd.value]
      omega
    rw [he, ih]
    simp only [List.forall_mem_cons]
    constructor
    · rintro ⟨hb, ht⟩
      exact ⟨BitVec.eq_of_toNat_eq hb, ht⟩
    · rintro ⟨rfl, ht⟩
      exact ⟨rfl, ht⟩

/-- The little-endian byte value is injective on fixed-length lists. -/
private theorem value_inj {xs ys : List (BitVec 8)} (hl : xs.length = ys.length)
    (h : ThumbAdd.value xs = ThumbAdd.value ys) : xs = ys := by
  apply List.ext_getElem hl
  intro i hi1 hi2
  apply BitVec.eq_of_toNat_eq
  rw [← value_byte xs i hi1, ← value_byte ys i hi2, h]

/-- Two words with equal decodings have equal byte lists. -/
theorem decode_inj {a b : AddReference.WordBytes}
    (h : AddReference.decode a = AddReference.decode b) :
    AddReference.bytes a = AddReference.bytes b := by
  have hla : (AddReference.bytes a).reverse.length = 32 := by simp [AddReference.bytes]
  have hlb : (AddReference.bytes b).reverse.length = 32 := by simp [AddReference.bytes]
  have hta := ThumbMul.value_lt (AddReference.bytes a).reverse
  rw [hla] at hta
  have htb := ThumbMul.value_lt (AddReference.bytes b).reverse
  rw [hlb] at htb
  have hpow : (256:Nat)^32 = 2^256 := by norm_num
  rw [hpow] at hta htb
  have hv : ThumbAdd.value (AddReference.bytes a).reverse =
      ThumbAdd.value (AddReference.bytes b).reverse := by
    have hto := congrArg BitVec.toNat h
    rw [AddReference.decode_value, AddReference.decode_value] at hto
    simp only [BitVec.toNat_ofNat] at hto
    rw [Nat.mod_eq_of_lt hta, Nat.mod_eq_of_lt htb] at hto
    exact hto
  have hrev := value_inj (by simp [AddReference.bytes]) hv
  exact List.reverse_inj.mp hrev

/-- A word decodes to zero iff its little-endian byte value is zero. -/
theorem decode_zero_iff (a : AddReference.WordBytes) :
    AddReference.decode a = 0 ↔ ThumbAdd.value (AddReference.bytes a) = 0 := by
  have hlen : (AddReference.bytes a).reverse.length = 32 := by simp [AddReference.bytes]
  have hlt := ThumbMul.value_lt (AddReference.bytes a).reverse
  rw [hlen] at hlt
  have hpow : (256:Nat)^32 = 2^256 := by norm_num
  rw [hpow] at hlt
  constructor
  · intro h
    have hv0 : ThumbAdd.value (AddReference.bytes a).reverse = 0 := by
      have hto := congrArg BitVec.toNat h
      rw [AddReference.decode_value] at hto
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hto
      simpa using hto
    have hz := (value_zero_iff _).mp hv0
    exact (value_zero_iff _).mpr (fun b hb => hz b (List.mem_reverse.mpr hb))
  · intro h
    have hz := (value_zero_iff _).mp h
    have hv0 : ThumbAdd.value (AddReference.bytes a).reverse = 0 :=
      (value_zero_iff _).mpr (fun b hb => hz b (List.mem_reverse.mp hb))
    rw [AddReference.decode_value, hv0]
    simp

/-- Dropping one byte of the big-endian list splits off the indexed byte. -/
private theorem bytes_drop_succ (a : AddReference.WordBytes) (n : Usize)
    (ha : n.val < a.val.length) :
    (AddReference.bytes a).drop n.val =
      U8.bv (a.val[n.val]) :: (AddReference.bytes a).drop (n.val + 1) := by
  have hsize := AddReference.size a
  have ha' : n.val < (AddReference.bytes a).length := by
    simp [AddReference.bytes]
    omega
  rw [List.drop_eq_getElem_cons ha']
  simp [AddReference.bytes, List.getElem_map]

/-- The forward zero-scan returns whether the remaining little-endian value is zero. -/
private theorem iszero_loop (a : AddReference.WordBytes) (n : Usize) (hn : n.val ≤ 32) :
    ∃ r, evm_ref.word_iszero_loop (XorReference.rangeFrom n) a = ok r ∧
      r = decide (ThumbAdd.value ((AddReference.bytes a).drop n.val) = 0) := by
  unfold evm_ref.word_iszero_loop
  rw [Aeneas.Std.loop.eq_1]
  by_cases h32 : n.val = 32
  · have hn' : n = 32#usize := by scalar_tac
    subst n
    refine ⟨true, ?_, ?_⟩
    · simp [evm_ref.word_iszero_loop.body, XorReference.next32]
    · have hl : (AddReference.bytes a).length = 32 := by simp [AddReference.bytes]
      have hd : (AddReference.bytes a).drop (32#usize).val = [] := by
        rw [show (32#usize).val = 32 by decide, ← hl, List.drop_length]
      rw [hd]
      simp [ThumbAdd.value]
  · have hlt : n.val < 32 := by omega
    have hn1 : (n.wrapping_add 1#usize).val = n.val + 1 := XorReference.next_val n hlt
    have ha : n.val < a.val.length := by rwa [AddReference.size]
    have hread : a.index_usize n = ok a.val[n.val] := by
      simp [Aeneas.Std.Array.index_usize, List.getElem?_eq_getElem ha]
    have hnext : XorReference.next (XorReference.rangeFrom n) =
        ok (.some n, XorReference.rangeFrom (n.wrapping_add 1#usize)) := XorReference.next_lt n hlt
    have hdrop := bytes_drop_succ a n ha
    by_cases hz : a.val[n.val].val = 0
    · have hz0 : a.val[n.val] = 0#u8 := UScalar.eq_of_val_eq (by rw [hz]; simp)
      have hbody : evm_ref.word_iszero_loop.body a (XorReference.rangeFrom n) =
          ok (ControlFlow.cont (XorReference.rangeFrom (n.wrapping_add 1#usize))) := by
        simp [evm_ref.word_iszero_loop.body, hnext, hread, hz0]
      obtain ⟨r, hr, hres⟩ := iszero_loop a (n.wrapping_add 1#usize) (by omega)
      refine ⟨r, ?_, ?_⟩
      · simpa [hbody, evm_ref.word_iszero_loop] using hr
      · rw [hres, hn1, hdrop]
        simp [ThumbAdd.value, hz]
    · have hne : a.val[n.val] ≠ 0#u8 := by
        intro hc
        rw [hc] at hz
        exact hz (by simp)
      have hbody : evm_ref.word_iszero_loop.body a (XorReference.rangeFrom n) =
          ok (ControlFlow.done false) := by
        simp [evm_ref.word_iszero_loop.body, hnext, hread]
        exact hz
      refine ⟨false, ?_, ?_⟩
      · simp [hbody]
      · rw [hn1] at *
        rw [hdrop]
        have hne' : ThumbAdd.value
            (U8.bv (a.val[n.val]) :: (AddReference.bytes a).drop (n.val + 1)) ≠ 0 := by
          intro hc
          simp only [ThumbAdd.value, U8.bv_toNat] at hc
          omega
        exact decide_eq_false hne' |>.symm
termination_by 32 - n.val
decreasing_by
  show 32 - (n.wrapping_add 1#usize).val < 32 - n.val
  omega

/-- The forward equality scan returns whether the remaining values agree. -/
private theorem weq_loop (a b : AddReference.WordBytes) (n : Usize) (hn : n.val ≤ 32) :
    ∃ r, evm_ref.words_equal_loop (XorReference.rangeFrom n) a b = ok r ∧
      r = decide (ThumbAdd.value ((AddReference.bytes a).drop n.val) =
        ThumbAdd.value ((AddReference.bytes b).drop n.val)) := by
  unfold evm_ref.words_equal_loop
  rw [Aeneas.Std.loop.eq_1]
  by_cases h32 : n.val = 32
  · have hn' : n = 32#usize := by scalar_tac
    subst n
    refine ⟨true, ?_, ?_⟩
    · simp [evm_ref.words_equal_loop.body, XorReference.next32]
    · have hla : (AddReference.bytes a).length = 32 := by simp [AddReference.bytes]
      have hlb : (AddReference.bytes b).length = 32 := by simp [AddReference.bytes]
      have hda : (AddReference.bytes a).drop (32#usize).val = [] := by
        rw [show (32#usize).val = 32 by decide, ← hla, List.drop_length]
      have hdb : (AddReference.bytes b).drop (32#usize).val = [] := by
        rw [show (32#usize).val = 32 by decide, ← hlb, List.drop_length]
      rw [hda, hdb]
      simp [ThumbAdd.value]
  · have hlt : n.val < 32 := by omega
    have hn1 : (n.wrapping_add 1#usize).val = n.val + 1 := XorReference.next_val n hlt
    have ha : n.val < a.val.length := by rwa [AddReference.size]
    have hb : n.val < b.val.length := by rwa [AddReference.size]
    have hreada : a.index_usize n = ok a.val[n.val] := by
      simp [Aeneas.Std.Array.index_usize, List.getElem?_eq_getElem ha]
    have hreadb : b.index_usize n = ok b.val[n.val] := by
      simp [Aeneas.Std.Array.index_usize, List.getElem?_eq_getElem hb]
    have hnext : XorReference.next (XorReference.rangeFrom n) =
        ok (.some n, XorReference.rangeFrom (n.wrapping_add 1#usize)) := XorReference.next_lt n hlt
    have hdropa := bytes_drop_succ a n ha
    have hdropb := bytes_drop_succ b n hb
    by_cases hv : a.val[n.val] = b.val[n.val]
    · have hbody : evm_ref.words_equal_loop.body a b (XorReference.rangeFrom n) =
          ok (ControlFlow.cont (XorReference.rangeFrom (n.wrapping_add 1#usize))) := by
        simp [evm_ref.words_equal_loop.body, hnext, hreada, hreadb, hv]
      obtain ⟨r, hr, hres⟩ := weq_loop a b (n.wrapping_add 1#usize) (by omega)
      refine ⟨r, ?_, ?_⟩
      · simpa [hbody, evm_ref.words_equal_loop] using hr
      · rw [hres, hn1, hdropa, hdropb, hv]
        simp [ThumbAdd.value]
    · have hbody : evm_ref.words_equal_loop.body a b (XorReference.rangeFrom n) =
          ok (ControlFlow.done false) := by
        simp [evm_ref.words_equal_loop.body, hnext, hreada, hreadb]
        intro hc
        exact hv (UScalar.eq_of_val_eq hc)
      refine ⟨false, ?_, ?_⟩
      · simp [hbody]
      · rw [hdropa, hdropb]
        have hne' : ThumbAdd.value
            (U8.bv (a.val[n.val]) :: (AddReference.bytes a).drop (n.val + 1)) ≠
          ThumbAdd.value
            (U8.bv (b.val[n.val]) :: (AddReference.bytes b).drop (n.val + 1)) := by
          intro hc
          simp only [ThumbAdd.value, U8.bv_toNat] at hc
          have hla : ((AddReference.bytes a).drop (n.val + 1)).length = 32 - n.val - 1 := by
            simp [AddReference.bytes]; omega
          have hlb : ((AddReference.bytes b).drop (n.val + 1)).length = 32 - n.val - 1 := by
            simp [AddReference.bytes]; omega
          have hlt_a := ThumbMul.value_lt ((AddReference.bytes a).drop (n.val + 1))
          rw [hla] at hlt_a
          have hlt_b := ThumbMul.value_lt ((AddReference.bytes b).drop (n.val + 1))
          rw [hlb] at hlt_b
          have h1 : a.val[n.val].val < 256 := by
            have := a.val[n.val].bv.isLt
            simpa using this
          have h2 : b.val[n.val].val < 256 := by
            have := b.val[n.val].bv.isLt
            simpa using this
          have hhead : a.val[n.val].val = b.val[n.val].val := by omega
          exact hv (UScalar.eq_of_val_eq hhead)
        exact decide_eq_false hne' |>.symm
termination_by 32 - n.val
decreasing_by
  show 32 - (n.wrapping_add 1#usize).val < 32 - n.val
  omega

/-- The extracted zero-scan decides whether the decoded word is zero. -/
theorem word_iszero_agrees (a : AddReference.WordBytes) :
    evm_ref.word_iszero a = ok (decide (AddReference.decode a = 0)) := by
  obtain ⟨r, hr, hres⟩ := iszero_loop a 0#usize (by simp)
  unfold evm_ref.word_iszero
  refine Eq.trans hr ?_
  rw [hres]
  simp only [show (↑0#usize : Nat) = 0 by decide, List.drop_zero]
  congr 1
  exact decide_eq_decide.mpr (decode_zero_iff a).symm

/-- AND replaces its two operands by their 256-bit bitwise AND. -/
theorem reference_and_exact (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 22#u8)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) :
    ∃ p : Usize, ∃ stk : alloc.vec.Vec AddReference.WordBytes, ∃ w : AddReference.WordBytes,
      p.val = m.pc.val + 1 ∧ stk.val = pre ++ [w] ∧
      AddReference.decode w = AddReference.decode top &&& AddReference.decode second ∧
      evm_ref.step m = ok (.Running, {m with pc := p, stack := stk}) := by
  have hbody : evm_ref.step m = binaryBody (fun second top => evm_ref.and_word top second) m := by
    simp [evm_ref.step, hrun, core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq,
      alloc.vec.Vec.len, rust_primitives.sequence.seq_len, UScalar.le_equiv,
      Nat.not_le.mpr hpc, code_index _ _ hpc, hop]
    rfl
  obtain ⟨w, hw, hv⟩ := BitwiseReference.and_word_word top second
  obtain ⟨p, stk, hp, hstk, hstep⟩ := binary_success m hrun hpc _ hbody pre second top w hs hw
  exact ⟨p, stk, w, hp, hstk, hv, hstep⟩

/-- OR replaces its two operands by their 256-bit bitwise OR. -/
theorem reference_or_exact (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 23#u8)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) :
    ∃ p : Usize, ∃ stk : alloc.vec.Vec AddReference.WordBytes, ∃ w : AddReference.WordBytes,
      p.val = m.pc.val + 1 ∧ stk.val = pre ++ [w] ∧
      AddReference.decode w = AddReference.decode top ||| AddReference.decode second ∧
      evm_ref.step m = ok (.Running, {m with pc := p, stack := stk}) := by
  have hbody : evm_ref.step m = binaryBody (fun second top => evm_ref.or_word top second) m := by
    simp [evm_ref.step, hrun, core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq,
      alloc.vec.Vec.len, rust_primitives.sequence.seq_len, UScalar.le_equiv,
      Nat.not_le.mpr hpc, code_index _ _ hpc, hop]
    rfl
  obtain ⟨w, hw, hv⟩ := BitwiseReference.or_word_word top second
  obtain ⟨p, stk, hp, hstk, hstep⟩ := binary_success m hrun hpc _ hbody pre second top w hs hw
  exact ⟨p, stk, w, hp, hstk, hv, hstep⟩

/-- One big-endian byte step: the reversed suffix value splits off the head byte. -/
private theorem value_reverse_drop_step (a : AddReference.WordBytes) (n : Usize)
    (h : n.val < 32) (ha : n.val < a.val.length) :
    ThumbAdd.value ((AddReference.bytes a).drop n.val).reverse =
      ThumbAdd.value ((AddReference.bytes a).drop (n.val + 1)).reverse +
        256 ^ (32 - n.val - 1) * (a.val[n.val]'ha).val := by
  have hdrop := bytes_drop_succ a n ha
  have hlen : ((AddReference.bytes a).drop (n.val + 1)).length = 32 - n.val - 1 := by
    simp [AddReference.bytes]; omega
  rw [hdrop, List.reverse_cons, ThumbMul.value_append, List.length_reverse, hlen]
  simp [ThumbAdd.value]

private theorem lt_of_lt_head {m u v x y : Nat} (hu : u < 256 ^ m) (hxy : x < y) :
    u + 256 ^ m * x < v + 256 ^ m * y := by
  have hp : 0 < 256 ^ m := Nat.pow_pos (by decide)
  have h1 : u + 256 ^ m * x < 256 ^ m + 256 ^ m * x := Nat.add_lt_add_right hu _
  have h2 : 256 ^ m + 256 ^ m * x = 256 ^ m * (x + 1) := by
    rw [Nat.mul_succ, Nat.add_comm]
  have h3 : 256 ^ m * (x + 1) ≤ 256 ^ m * y := Nat.mul_le_mul_left _ hxy
  omega

/-- The forward unsigned-less scan decides the comparison of the reversed
suffix values. -/
private theorem words_lt_loop_agrees (a b : AddReference.WordBytes) (n : Usize)
    (hn : n.val ≤ 32) :
    ∃ r, evm_ref.words_lt_loop (XorReference.rangeFrom n) a b = ok r ∧
      r = decide (ThumbAdd.value ((AddReference.bytes a).drop n.val).reverse <
        ThumbAdd.value ((AddReference.bytes b).drop n.val).reverse) := by
  unfold evm_ref.words_lt_loop
  rw [Aeneas.Std.loop.eq_1]
  by_cases h32 : n.val = 32
  · have hn' : n = 32#usize := by scalar_tac
    subst n
    refine ⟨false, ?_, ?_⟩
    · simp [evm_ref.words_lt_loop.body, XorReference.next32]
    · have hla : ((AddReference.bytes a).drop (32#usize).val).reverse = [] := by
        have hl : (AddReference.bytes a).length = 32 := by simp [AddReference.bytes]
        rw [show (32#usize).val = 32 by decide, ← hl, List.drop_length]
        rfl
      have hlb : ((AddReference.bytes b).drop (32#usize).val).reverse = [] := by
        have hl : (AddReference.bytes b).length = 32 := by simp [AddReference.bytes]
        rw [show (32#usize).val = 32 by decide, ← hl, List.drop_length]
        rfl
      rw [hla, hlb]
      simp [ThumbAdd.value]
  · have hlt : n.val < 32 := by omega
    have hn1 : (n.wrapping_add 1#usize).val = n.val + 1 := XorReference.next_val n hlt
    have ha : n.val < a.val.length := by rwa [AddReference.size]
    have hb : n.val < b.val.length := by rwa [AddReference.size]
    have hreada : a.index_usize n = ok a.val[n.val] := by
      simp [Aeneas.Std.Array.index_usize, List.getElem?_eq_getElem ha]
    have hreadb : b.index_usize n = ok b.val[n.val] := by
      simp [Aeneas.Std.Array.index_usize, List.getElem?_eq_getElem hb]
    have hnext : XorReference.next (XorReference.rangeFrom n) =
        ok (.some n, XorReference.rangeFrom (n.wrapping_add 1#usize)) := XorReference.next_lt n hlt
    have hva := value_reverse_drop_step a n hlt ha
    have hvb := value_reverse_drop_step b n hlt hb
    have hba : ThumbAdd.value ((AddReference.bytes a).drop (n.val + 1)).reverse <
        256 ^ (32 - n.val - 1) := by
      have hlen : ((AddReference.bytes a).drop (n.val + 1)).reverse.length = 32 - n.val - 1 := by
        simp [AddReference.bytes]; omega
      have := ThumbMul.value_lt ((AddReference.bytes a).drop (n.val + 1)).reverse
      rwa [hlen] at this
    have hbb : ThumbAdd.value ((AddReference.bytes b).drop (n.val + 1)).reverse <
        256 ^ (32 - n.val - 1) := by
      have hlen : ((AddReference.bytes b).drop (n.val + 1)).reverse.length = 32 - n.val - 1 := by
        simp [AddReference.bytes]; omega
      have := ThumbMul.value_lt ((AddReference.bytes b).drop (n.val + 1)).reverse
      rwa [hlen] at this
    have hhead_val : (a.val[n.val]'ha).val = a.val[n.val].val := rfl
    have hhead_val_b : (b.val[n.val]'hb).val = b.val[n.val].val := rfl
    by_cases hxy : a.val[n.val].val < b.val[n.val].val
    · have hU : (a.val[n.val]).val < (b.val[n.val]).val := hxy
      have hbody : evm_ref.words_lt_loop.body a b (XorReference.rangeFrom n) =
          ok (ControlFlow.done true) := by
        simp [evm_ref.words_lt_loop.body, hnext, hreada, hreadb, hU]
      refine ⟨true, ?_, ?_⟩
      · simp [hbody]
      · rw [hva, hvb]
        have hxy' : (a.val[n.val]'ha).val < (b.val[n.val]'hb).val := by
          rw [hhead_val, hhead_val_b]; exact hxy
        have hgoal : ThumbAdd.value ((AddReference.bytes a).drop (n.val + 1)).reverse +
            256 ^ (32 - n.val - 1) * (a.val[n.val]'ha).val <
          ThumbAdd.value ((AddReference.bytes b).drop (n.val + 1)).reverse +
            256 ^ (32 - n.val - 1) * (b.val[n.val]'hb).val :=
          lt_of_lt_head hba hxy'
        simp only [hgoal, decide_true]
    · by_cases hyx : b.val[n.val].val < a.val[n.val].val
      · have hUa : ¬ (a.val[n.val]).val < (b.val[n.val]).val := hxy
        have hUb : (b.val[n.val]).val < (a.val[n.val]).val := hyx
        have hbody : evm_ref.words_lt_loop.body a b (XorReference.rangeFrom n) =
            ok (ControlFlow.done false) := by
          simp [evm_ref.words_lt_loop.body, hnext, hreada, hreadb, hUa, hUb]
        refine ⟨false, ?_, ?_⟩
        · simp [hbody]
        · rw [hva, hvb]
          have hyx' : (b.val[n.val]'hb).val < (a.val[n.val]'ha).val := by
            rw [hhead_val, hhead_val_b]; exact hyx
          have hgt : ThumbAdd.value ((AddReference.bytes b).drop (n.val + 1)).reverse +
              256 ^ (32 - n.val - 1) * (b.val[n.val]'hb).val <
            ThumbAdd.value ((AddReference.bytes a).drop (n.val + 1)).reverse +
              256 ^ (32 - n.val - 1) * (a.val[n.val]'ha).val :=
            lt_of_lt_head hbb hyx'
          simp only [show ¬ (ThumbAdd.value ((AddReference.bytes a).drop (n.val + 1)).reverse +
              256 ^ (32 - n.val - 1) * (a.val[n.val]'ha).val <
            ThumbAdd.value ((AddReference.bytes b).drop (n.val + 1)).reverse +
              256 ^ (32 - n.val - 1) * (b.val[n.val]'hb).val) from by omega, decide_false]
      · have hUa : ¬ (a.val[n.val]).val < (b.val[n.val]).val := hxy
        have hUb : ¬ (b.val[n.val]).val < (a.val[n.val]).val := hyx
        have hhead : a.val[n.val].val = b.val[n.val].val := by omega
        have hhead' : (a.val[n.val]'ha).val = (b.val[n.val]'hb).val := by
          rw [hhead_val, hhead_val_b]; exact hhead
        have hbody : evm_ref.words_lt_loop.body a b (XorReference.rangeFrom n) =
            ok (ControlFlow.cont (XorReference.rangeFrom (n.wrapping_add 1#usize))) := by
          simp [evm_ref.words_lt_loop.body, hnext, hreada, hreadb, hUa, hUb]
        obtain ⟨r, hr, hres⟩ :=
          words_lt_loop_agrees a b (n.wrapping_add 1#usize) (by omega)
        refine ⟨r, ?_, ?_⟩
        · simpa [hbody, evm_ref.words_lt_loop] using hr
        · rw [hres]
          have hstep : ((n.wrapping_add 1#usize).val) = n.val + 1 := hn1
          simp only [hstep, hva, hvb, hhead']
          apply decide_eq_decide.mpr
          omega
termination_by 32 - n.val
decreasing_by
  show 32 - (n.wrapping_add 1#usize).val < 32 - n.val
  omega

/-- The extracted unsigned-less scan decides decoded word comparison. -/
theorem words_lt_agrees (a b : AddReference.WordBytes) :
    evm_ref.words_lt a b = ok (decide (AddReference.decode a < AddReference.decode b)) := by
  obtain ⟨r, hr, hres⟩ := words_lt_loop_agrees a b 0#usize (by simp)
  have hda : (AddReference.decode a).toNat =
      ThumbAdd.value (AddReference.bytes a).reverse := by
    rw [AddReference.decode_value]
    exact Nat.mod_eq_of_lt (by
      have hlen : (AddReference.bytes a).reverse.length = 32 := by simp [AddReference.bytes]
      have := ThumbMul.value_lt (AddReference.bytes a).reverse
      rw [hlen] at this
      have hpow : (256:Nat)^32 = 2^256 := by norm_num
      rwa [hpow] at this)
  have hdb : (AddReference.decode b).toNat =
      ThumbAdd.value (AddReference.bytes b).reverse := by
    rw [AddReference.decode_value]
    exact Nat.mod_eq_of_lt (by
      have hlen : (AddReference.bytes b).reverse.length = 32 := by simp [AddReference.bytes]
      have := ThumbMul.value_lt (AddReference.bytes b).reverse
      rw [hlen] at this
      have hpow : (256:Nat)^32 = 2^256 := by norm_num
      rwa [hpow] at this)
  unfold evm_ref.words_lt
  refine Eq.trans hr ?_
  rw [hres]
  simp only [show (↑0#usize : Nat) = 0 by decide, List.drop_zero]
  congr 1
  exact decide_eq_decide.mpr (by rw [BitVec.lt_def, hda, hdb])

/-- The top byte divided by 128 is the decoded word divided by 2^255. -/
private theorem decode_div_top (a : AddReference.WordBytes) :
    (AddReference.decode a).toNat / 2^255 =
      (a.val[0]'(by rw [AddReference.size]; decide)).val / 128 := by
  have h0 : (0:Nat) < a.val.length := by rw [AddReference.size]; decide
  have hb := decode_byte_value a 0 (by decide)
  have hb' : (AddReference.decode a).toNat / 2^248 % 256 = (a.val[0]'h0).val := by
    have h1 : (AddReference.decode a).toNat >>> (8 * (31 - 0)) % 256 =
        (AddReference.decode a).toNat / 2^248 % 256 := by
      rw [show (8 * (31 - 0)) = 248 by decide, Nat.shiftRight_eq_div_pow]
    rw [← h1]
    exact hb
  have hlt : (AddReference.decode a).toNat < 2^256 := (AddReference.decode a).isLt
  have h256 : (AddReference.decode a).toNat / 2^248 < 256 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2^248)]
    have : (256:Nat) * 2^248 = 2^256 := by norm_num
    rw [this]; exact hlt
  have hq : (AddReference.decode a).toNat / 2^248 = (a.val[0]'h0).val := by
    rwa [Nat.mod_eq_of_lt h256] at hb'
  rw [← hq]
  rw [show (2:Nat)^255 = 2^248 * 2^7 by norm_num, Nat.div_div_eq_div_mul]
  norm_num

/-- The sign bit of the decoded word is the high bit of byte 0. -/
private theorem msb_decode (a : AddReference.WordBytes) :
    (AddReference.decode a).msb =
      decide (128 ≤ (a.val[0]'(by rw [AddReference.size]; decide)).val) := by
  have h := decode_div_top a
  have h0 : (0:Nat) < a.val.length := by rw [AddReference.size]; decide
  have hb0 : (a.val[0]'h0).val < 256 := by
    have := (a.val[0]'h0).bv.isLt
    simpa using this
  rw [BitVec.msb_eq_decide, show 256 - 1 = 255 by decide]
  apply decide_eq_decide.mpr
  have hl : 2^255 ≤ (AddReference.decode a).toNat ↔
      1 ≤ (AddReference.decode a).toNat / 2^255 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2^255)]
    constructor <;> intro hh
    · nlinarith
    · simpa using hh
  rw [hl, h]
  rw [Nat.one_le_div_iff (by decide : 0 < 128)]

/-- Signed-to-unsigned comparison: the sign bits decide first, otherwise the
unsigned comparison of the two words applies. -/
private theorem toInt_lt_iff (x y : BitVec 256) :
    x.toInt < y.toInt ↔
      (x.msb ≠ y.msb ∧ x.msb = true) ∨ (x.msb = y.msb ∧ x < y) := by
  have hneg : ∀ (z : BitVec 256), z.msb = true →
      z.toInt = (z.toNat : Int) - ((2^256 : Nat) : Int) := by
    intro z hz
    rw [BitVec.toInt_eq_msb_cond, ite_eq_left hz]
  have hnonneg : ∀ (z : BitVec 256), z.msb = false → z.toInt = (z.toNat : Int) := by
    intro z hz
    rw [BitVec.toInt_eq_msb_cond, ite_eq_right (by simp [hz])]
  have hx := x.isLt
  have hy := y.isLt
  have hlt : ∀ (u v : BitVec 256), u < v ↔ u.toNat < v.toNat := fun u v => BitVec.lt_def
  have hxI : (x.toNat : Int) < ((2^256 : Nat) : Int) := by exact_mod_cast hx
  have hyI : (y.toNat : Int) < ((2^256 : Nat) : Int) := by exact_mod_cast hy
  have hxI0 : (0 : Int) ≤ (x.toNat : Int) := by positivity
  have hyI0 : (0 : Int) ≤ (y.toNat : Int) := by positivity
  cases hxm : x.msb <;> cases hym : y.msb
  · rw [hnonneg x hxm, hnonneg y hym, hlt]
    simp only [Bool.false_eq_true, false_and, false_or, ne_eq, not_true_eq_false, true_and]
    constructor
    · intro hh
      exact_mod_cast hh
    · intro hh
      exact_mod_cast hh
  · rw [hnonneg x hxm, hneg y hym]
    constructor
    · intro hh
      omega
    · rintro (h | h)
      · simp at h
      · simp [hxm, hym] at h
  · rw [hneg x hxm, hnonneg y hym]
    constructor
    · intro _
      exact Or.inl ⟨by simp, rfl⟩
    · intro _
      omega
  · rw [hneg x hxm, hneg y hym]
    simp only [ne_eq, not_true_eq_false, true_and, and_true, false_or]
    constructor
    · intro hh
      apply BitVec.lt_def.mpr
      have : (x.toNat : Int) < (y.toNat : Int) := by omega
      exact_mod_cast this
    · intro hh
      have := BitVec.lt_def.mp hh
      have : (x.toNat : Int) < (y.toNat : Int) := by exact_mod_cast this
      omega

/-- Shifting a byte right by seven gives its high bit. -/
private theorem u8_shr7 (x : U8) :
    ∃ r : U8, x >>> 7#i32 = ok r ∧ r.val = x.val / 128 := by
  refine ⟨UScalar.mk (ty := .U8) (x.bv >>> 7), ?_, ?_⟩
  · change UScalar.shiftRight_IScalar x 7#i32 = _
    simp [UScalar.shiftRight_IScalar, UScalar.shiftRight]
  · simp only [UScalar.val, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem u8_index_val {a : AddReference.WordBytes} {x : U8}
    (h : a.index_usize 0#usize = ok x) :
    x.val = (a.val[0]'(by rw [AddReference.size]; decide)).val := by
  have h0 : (0:Nat) < a.val.length := by rw [AddReference.size]; decide
  have hx := h
  simp [Aeneas.Std.Array.index_usize] at hx
  rw [hx]

private theorem u8_bne_true (x y : U8) (h : ¬ x.val = y.val) :
    (x != y) = true := by
  have hne : x ≠ y := fun hc => h (by rw [hc])
  simp [bne_iff_ne, hne]

private theorem u8_bne_false (x y : U8) (h : x.val = y.val) :
    (x != y) = false := by
  have heq : x = y := UScalar.eq_of_val_eq h
  simp [heq]

private theorem u8_bne_zero (x : U8) (hx : x.val = 0 ∨ x.val = 1) :
    (x != 0#u8) = decide (x.val = 1) := by
  by_cases h : x.val = 1
  · have hne : x ≠ 0#u8 := fun hc => by
      have h0 : x.val = 0 := by rw [hc]; rfl
      omega
    simp [bne_iff_ne, hne, decide_eq_true h]
  · have h0v : x.val = 0 := by omega
    have h0 : x = 0#u8 := UScalar.eq_of_val_eq h0v
    simp [h0]

/-- The extracted signed-less operation decides the comparison of the decoded
two's-complement integers. -/
theorem words_slt_agrees (a b : AddReference.WordBytes) :
    evm_ref.words_slt a b =
      ok (decide ((AddReference.decode a).toInt < (AddReference.decode b).toInt)) := by
  unfold evm_ref.words_slt
  have h0a : (0:Nat) < a.val.length := by rw [AddReference.size]; decide
  have h0b : (0:Nat) < b.val.length := by rw [AddReference.size]; decide
  obtain ⟨xa, hxa⟩ : ∃ x : U8, a.index_usize 0#usize = ok x :=
    ⟨a.val[0]'h0a, by simp [Aeneas.Std.Array.index_usize]⟩
  obtain ⟨xb, hxb⟩ : ∃ x : U8, b.index_usize 0#usize = ok x :=
    ⟨b.val[0]'h0b, by simp [Aeneas.Std.Array.index_usize]⟩
  obtain ⟨sa, hsa, hsaval⟩ := u8_shr7 xa
  obtain ⟨sb, hsb, hsbval⟩ := u8_shr7 xb
  rw [hxa, hxb]
  simp only [bind_ok]
  rw [hsa, hsb]
  simp only [bind_ok]
  have hxav : xa.val = (a.val[0]'h0a).val := u8_index_val hxa
  have hxbv : xb.val = (b.val[0]'h0b).val := u8_index_val hxb
  have hxalt : xa.val < 256 := by have := xa.bv.isLt; simpa using this
  have hxblt : xb.val < 256 := by have := xb.bv.isLt; simpa using this
  have hmsba : (AddReference.decode a).msb = decide (sa.val = 1) := by
    rw [msb_decode a, decide_eq_decide]
    rw [← hxav, hsaval]; omega
  have hmsbb : (AddReference.decode b).msb = decide (sb.val = 1) := by
    rw [msb_decode b, decide_eq_decide]
    rw [← hxbv, hsbval]; omega
  have hsa01 : sa.val = 0 ∨ sa.val = 1 := by omega
  have hsb01 : sb.val = 0 ∨ sb.val = 1 := by omega
  by_cases hbits : sa.val = sb.val
  · have hne := u8_bne_false sa sb hbits
    rw [hne]
    simp only [Bool.false_eq_true, ite_false]
    rw [words_lt_agrees a b]
    apply congrArg ok
    apply decide_eq_decide.mpr
    rw [toInt_lt_iff]
    have hma : (AddReference.decode a).msb = (AddReference.decode b).msb := by
      rw [hmsba, hmsbb, decide_eq_decide]
      omega
    simp [hma]
  · have hne := u8_bne_true sa sb hbits
    rw [hne]
    simp only [ite_true]
    apply congrArg ok
    have hbz : (sa != 0#u8) = decide (sa.val = 1) := u8_bne_zero sa hsa01
    rw [hbz]
    apply decide_eq_decide.mpr
    rw [toInt_lt_iff, hmsba, hmsbb]
    by_cases ha1 : sa.val = 1
    · have hb0 : sb.val = 0 := by omega
      simp [ha1, hb0]
    · have ha0 : sa.val = 0 := by omega
      have hb1 : sb.val = 1 := by omega
      simp [ha1, hb1]

/-- The extracted byte comparison decides decoded equality. -/
theorem words_equal_agrees (a b : AddReference.WordBytes) :
    evm_ref.words_equal a b = ok (decide (AddReference.decode a = AddReference.decode b)) := by
  obtain ⟨r, hr, hres⟩ := weq_loop a b 0#usize (by simp)
  have hiff : (ThumbAdd.value (AddReference.bytes a) = ThumbAdd.value (AddReference.bytes b)) ↔
      (AddReference.decode a = AddReference.decode b) := by
    constructor
    · intro h
      have hba : AddReference.bytes a = AddReference.bytes b :=
        value_inj (by simp [AddReference.bytes]) h
      unfold AddReference.decode
      rw [hba]
    · intro h
      exact congrArg ThumbAdd.value (decode_inj h)
  unfold evm_ref.words_equal
  refine Eq.trans hr ?_
  rw [hres]
  simp only [show (↑0#usize : Nat) = 0 by decide, List.drop_zero]
  congr 1
  exact decide_eq_decide.mpr hiff

private theorem decode_word_u8_val (b : U8) (w : AddReference.WordBytes)
    (hw : evm_ref.word_u8 b = ok w) :
    AddReference.decode w = BitVec.ofNat 256 b.val := by
  unfold evm_ref.word_u8 at hw
  have he := RustM.ok_injective hw
  subst w
  apply BitVec.eq_of_toNat_eq
  simp only [AddReference.decode, BitVec.toNat_setWidth, BitVec.fromBEBytes, BitVec.toNat_cast]
  change (BitVec.fromLEBytes (U8.bv b :: List.replicate 31 (0:BitVec 8))).toNat % 2^256 =
    b.val % 2^256
  rw [BitVec.fromLEBytes.eq_2,
    show BitVec.fromLEBytes (List.replicate 31 (0:BitVec 8)) = 0 by decide]
  simp [BitVec.toNat_setWidth]

/-- Shared shape for two-operand opcodes that choose their result word inside
each branch of a Boolean condition. -/
private def condPushBody
    (cond : AddReference.WordBytes → AddReference.WordBytes → RustM Bool)
    (yes no : RustM AddReference.WordBytes)
    (m : Machine) : RustM (Status × Machine) := do
  let (r, m₁) ← evm_ref.pop m
  let (r', m₂) ← evm_ref.pop m₁
  match r with
  | .Ok a =>
    match r' with
    | .Ok b => do
      let c ← cond b a
      if c then do
        let w ← yes
        let t ← evm_ref.push m₂ w
        let p ← t.pc + 1#usize
        ok (t.status, { t with pc := p })
      else do
        let w ← no
        let t ← evm_ref.push m₂ w
        let p ← t.pc + 1#usize
        ok (t.status, { t with pc := p })
    | .Err _ => ok (.Underflow, {m₂ with status := .Underflow})
  | .Err _ => ok (.Underflow, {m₂ with status := .Underflow})

/-- Shared shape for one-operand opcodes that choose their result word inside
each branch of a Boolean condition. -/
private def unaryCondBody
    (cond : AddReference.WordBytes → RustM Bool)
    (yes no : RustM AddReference.WordBytes)
    (m : Machine) : RustM (Status × Machine) := do
  let (r, m₁) ← evm_ref.pop m
  match r with
  | .Ok a => do
    let c ← cond a
    if c then do
      let w ← yes
      let t ← evm_ref.push m₁ w
      let p ← t.pc + 1#usize
      ok (t.status, { t with pc := p })
    else do
      let w ← no
      let t ← evm_ref.push m₁ w
      let p ← t.pc + 1#usize
      ok (t.status, { t with pc := p })
  | .Err _ => ok (.Underflow, {m₁ with status := .Underflow})

private theorem cond_two_success (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length)
    (cond : AddReference.WordBytes → AddReference.WordBytes → RustM Bool)
    (yes no : RustM AddReference.WordBytes)
    (hbody : evm_ref.step m = condPushBody cond yes no m)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top])
    (c : Bool) (hc : cond second top = ok c)
    (w : AddReference.WordBytes) (hw : (if c then yes else no) = ok w) :
    ∃ p : Usize, ∃ stk : alloc.vec.Vec AddReference.WordBytes,
      p.val = m.pc.val + 1 ∧ stk.val = pre ++ [w] ∧
      evm_ref.step m = ok (.Running, { m with pc := p, stack := stk }) := by
  obtain ⟨st₁, hst₁, hpop₁⟩ := pop_last m (pre ++ [second]) top hs
  obtain ⟨st₂, hst₂, hpop₂⟩ := pop_last {m with stack := st₁} pre second hst₁
  obtain ⟨p, hp, hpv⟩ := pc_add m.pc 1#usize (by scalar_tac)
  have hcap : pre.length + 1 ≤ Usize.max := by
    have hm := m.stack.property
    simp [hs] at hm
    omega
  let stk : alloc.vec.Vec AddReference.WordBytes := Slice.from (pre ++ [w]) (by simpa using hcap)
  have hpush : evm_ref.push {m with stack := st₂} w = ok {m with stack := stk} := by
    simp [evm_ref.push, alloc.vec.Vec.push, rust_primitives.sequence.seq_push, hst₂, hcap, stk]
    erw [Aeneas.Std.bind_ok]
  refine ⟨p, stk, by simpa using hpv, Slice.from_val _ _, ?_⟩
  simp only [hrun] at hpop₁ hpop₂ hpush
  rw [hbody]
  cases c
  · have hw' : no = ok w := by simpa using hw
    simp [condPushBody, hpop₁, hpop₂, hc, hw', hpush, hp, hrun]
  · have hw' : yes = ok w := by simpa using hw
    simp [condPushBody, hpop₁, hpop₂, hc, hw', hpush, hp, hrun]

private theorem cond_one_success (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length)
    (cond : AddReference.WordBytes → RustM Bool)
    (yes no : RustM AddReference.WordBytes)
    (hbody : evm_ref.step m = unaryCondBody cond yes no m)
    (pre : List AddReference.WordBytes) (a : AddReference.WordBytes)
    (hs : m.stack.val = pre ++ [a])
    (c : Bool) (hc : cond a = ok c)
    (w : AddReference.WordBytes) (hw : (if c then yes else no) = ok w) :
    ∃ p : Usize, ∃ stk : alloc.vec.Vec AddReference.WordBytes,
      p.val = m.pc.val + 1 ∧ stk.val = pre ++ [w] ∧
      evm_ref.step m = ok (.Running, { m with pc := p, stack := stk }) := by
  obtain ⟨st₁, hst₁, hpop₁⟩ := pop_last m pre a hs
  obtain ⟨p, hp, hpv⟩ := pc_add m.pc 1#usize (by scalar_tac)
  have hcap : pre.length + 1 ≤ Usize.max := by
    have hm := m.stack.property
    simp [hs] at hm
    omega
  let stk : alloc.vec.Vec AddReference.WordBytes := Slice.from (pre ++ [w]) (by simpa using hcap)
  have hpush : evm_ref.push {m with stack := st₁} w = ok {m with stack := stk} := by
    simp [evm_ref.push, alloc.vec.Vec.push, rust_primitives.sequence.seq_push, hst₁, hcap, stk]
    erw [Aeneas.Std.bind_ok]
  refine ⟨p, stk, by simpa using hpv, Slice.from_val _ _, ?_⟩
  simp only [hrun] at hpop₁ hpush
  rw [hbody]
  cases c
  · have hw' : no = ok w := by simpa using hw
    simp [unaryCondBody, hpop₁, hc, hw', hpush, hp, hrun]
  · have hw' : yes = ok w := by simpa using hw
    simp [unaryCondBody, hpop₁, hc, hw', hpush, hp, hrun]

/-- LT: push 1 iff the top word is unsigned-less than the second. -/
theorem reference_lt_exact (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 16#u8)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) :
    ∃ p : Usize, ∃ stk : alloc.vec.Vec AddReference.WordBytes, ∃ w : AddReference.WordBytes,
      p.val = m.pc.val + 1 ∧ stk.val = pre ++ [w] ∧
      AddReference.decode w =
        (if AddReference.decode top < AddReference.decode second then
          (1 : BitVec 256) else 0) ∧
      evm_ref.step m = ok (.Running, {m with pc := p, stack := stk}) := by
  let cond : AddReference.WordBytes → AddReference.WordBytes → RustM Bool :=
    fun second top => evm_ref.words_lt top second
  let yes : RustM AddReference.WordBytes := evm_ref.word_u8 1#u8
  let no : RustM AddReference.WordBytes := evm_ref.word_u8 0#u8
  have hbody : evm_ref.step m = condPushBody cond yes no m := by
    simp [evm_ref.step, hrun, core.cmp.PartialEq.ne.default,
      Status.Insts.CoreCmpPartialEqStatus.eq, alloc.vec.Vec.len,
      rust_primitives.sequence.seq_len, UScalar.le_equiv, Nat.not_le.mpr hpc,
      code_index _ _ hpc, hop, condPushBody, cond, yes, no]
    rfl
  have hwl := words_lt_agrees top second
  by_cases hq : AddReference.decode top < AddReference.decode second
  · have hc : cond second top = ok true := by
      simp only [cond]
      rw [hwl]
      simp [hq]
    obtain ⟨w, hw⟩ : ∃ w, evm_ref.word_u8 1#u8 = ok w := ⟨_, rfl⟩
    have hbr : (if true then yes else no) = ok w := by simpa [yes] using hw
    obtain ⟨p, stk, hp, hstk, hstep⟩ :=
      cond_two_success m hrun hpc cond yes no hbody pre second top hs true hc w hbr
    refine ⟨p, stk, w, hp, hstk, ?_, hstep⟩
    rw [decode_word_u8_val 1#u8 w hw]
    simp [hq]
  · have hc : cond second top = ok false := by
      simp only [cond]
      rw [hwl]
      simp [hq]
    obtain ⟨w, hw⟩ : ∃ w, evm_ref.word_u8 0#u8 = ok w := ⟨_, rfl⟩
    have hbr : (if false then yes else no) = ok w := by simpa [no] using hw
    obtain ⟨p, stk, hp, hstk, hstep⟩ :=
      cond_two_success m hrun hpc cond yes no hbody pre second top hs false hc w hbr
    refine ⟨p, stk, w, hp, hstk, ?_, hstep⟩
    rw [decode_word_u8_val 0#u8 w hw]
    simp [hq]

/-- GT: push 1 iff the top word is unsigned-greater than the second. -/
theorem reference_gt_exact (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 17#u8)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) :
    ∃ p : Usize, ∃ stk : alloc.vec.Vec AddReference.WordBytes, ∃ w : AddReference.WordBytes,
      p.val = m.pc.val + 1 ∧ stk.val = pre ++ [w] ∧
      AddReference.decode w =
        (if AddReference.decode top > AddReference.decode second then
          (1 : BitVec 256) else 0) ∧
      evm_ref.step m = ok (.Running, {m with pc := p, stack := stk}) := by
  let cond : AddReference.WordBytes → AddReference.WordBytes → RustM Bool :=
    fun second top => evm_ref.words_lt second top
  let yes : RustM AddReference.WordBytes := evm_ref.word_u8 1#u8
  let no : RustM AddReference.WordBytes := evm_ref.word_u8 0#u8
  have hbody : evm_ref.step m = condPushBody cond yes no m := by
    simp [evm_ref.step, hrun, core.cmp.PartialEq.ne.default,
      Status.Insts.CoreCmpPartialEqStatus.eq, alloc.vec.Vec.len,
      rust_primitives.sequence.seq_len, UScalar.le_equiv, Nat.not_le.mpr hpc,
      code_index _ _ hpc, hop, condPushBody, cond, yes, no]
    rfl
  have hwl := words_lt_agrees second top
  by_cases hq : AddReference.decode top > AddReference.decode second
  · have hq' : AddReference.decode second < AddReference.decode top := hq
    have hc : cond second top = ok true := by
      simp only [cond]
      rw [hwl]
      simp [hq']
    obtain ⟨w, hw⟩ : ∃ w, evm_ref.word_u8 1#u8 = ok w := ⟨_, rfl⟩
    have hbr : (if true then yes else no) = ok w := by simpa [yes] using hw
    obtain ⟨p, stk, hp, hstk, hstep⟩ :=
      cond_two_success m hrun hpc cond yes no hbody pre second top hs true hc w hbr
    refine ⟨p, stk, w, hp, hstk, ?_, hstep⟩
    rw [decode_word_u8_val 1#u8 w hw]
    simp [hq]
  · have hq' : ¬ AddReference.decode second < AddReference.decode top := hq
    have hc : cond second top = ok false := by
      simp only [cond]
      rw [hwl]
      simp [hq']
    obtain ⟨w, hw⟩ : ∃ w, evm_ref.word_u8 0#u8 = ok w := ⟨_, rfl⟩
    have hbr : (if false then yes else no) = ok w := by simpa [no] using hw
    obtain ⟨p, stk, hp, hstk, hstep⟩ :=
      cond_two_success m hrun hpc cond yes no hbody pre second top hs false hc w hbr
    refine ⟨p, stk, w, hp, hstk, ?_, hstep⟩
    rw [decode_word_u8_val 0#u8 w hw]
    simp [hq]

/-- SIGNEXTEND extends the sign bit of the low `b + 1` bytes through the
high bytes; indices at or above 31 leave the word unchanged. -/
theorem reference_signextend_exact (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 11#u8)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) :
    ∃ p : Usize, ∃ stk : alloc.vec.Vec AddReference.WordBytes, ∃ w : AddReference.WordBytes,
      p.val = m.pc.val + 1 ∧ stk.val = pre ++ [w] ∧
      evm_ref.signextend_word top second = ok w ∧
      evm_ref.step m = ok (.Running, {m with pc := p, stack := stk}) := by
  have hbody : evm_ref.step m =
      binaryBody (fun second top => evm_ref.signextend_word top second) m := by
    simp [evm_ref.step, hrun, core.cmp.PartialEq.ne.default,
      Status.Insts.CoreCmpPartialEqStatus.eq, alloc.vec.Vec.len,
      rust_primitives.sequence.seq_len, UScalar.le_equiv, Nat.not_le.mpr hpc,
      code_index _ _ hpc, hop]
    rfl
  obtain ⟨w, hw, _⟩ := SignExtendReference.signextend_word_agrees top second
  obtain ⟨p, stk, hp, hstk, hstep⟩ :=
    binary_success m hrun hpc (fun second top => evm_ref.signextend_word top second) hbody
      pre second top w hs hw
  exact ⟨p, stk, w, hp, hstk, hw, hstep⟩

/-- SLT pushes 1 iff the top word is signed-less than the second. -/
theorem reference_slt_exact (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 18#u8)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) :
    ∃ p : Usize, ∃ stk : alloc.vec.Vec AddReference.WordBytes, ∃ w : AddReference.WordBytes,
      p.val = m.pc.val + 1 ∧ stk.val = pre ++ [w] ∧
      AddReference.decode w =
        (if (AddReference.decode top).toInt < (AddReference.decode second).toInt then
          (1 : BitVec 256) else 0) ∧
      evm_ref.step m = ok (.Running, {m with pc := p, stack := stk}) := by
  let cond : AddReference.WordBytes → AddReference.WordBytes → RustM Bool :=
    fun second top => evm_ref.words_slt top second
  let yes : RustM AddReference.WordBytes := evm_ref.word_u8 1#u8
  let no : RustM AddReference.WordBytes := evm_ref.word_u8 0#u8
  have hbody : evm_ref.step m = condPushBody cond yes no m := by
    simp [evm_ref.step, hrun, core.cmp.PartialEq.ne.default,
      Status.Insts.CoreCmpPartialEqStatus.eq, alloc.vec.Vec.len,
      rust_primitives.sequence.seq_len, UScalar.le_equiv, Nat.not_le.mpr hpc,
      code_index _ _ hpc, hop, condPushBody, cond, yes, no]
    rfl
  have hwl := words_slt_agrees top second
  by_cases hq : (AddReference.decode top).toInt < (AddReference.decode second).toInt
  · have hc : cond second top = ok true := by
      simp only [cond]
      rw [hwl]
      simp [hq]
    obtain ⟨w, hw⟩ : ∃ w, evm_ref.word_u8 1#u8 = ok w := ⟨_, rfl⟩
    have hbr : (if true then yes else no) = ok w := by simpa [yes] using hw
    obtain ⟨p, stk, hp, hstk, hstep⟩ :=
      cond_two_success m hrun hpc cond yes no hbody pre second top hs true hc w hbr
    refine ⟨p, stk, w, hp, hstk, ?_, hstep⟩
    rw [decode_word_u8_val 1#u8 w hw]
    simp [hq]
  · have hc : cond second top = ok false := by
      simp only [cond]
      rw [hwl]
      simp [hq]
    obtain ⟨w, hw⟩ : ∃ w, evm_ref.word_u8 0#u8 = ok w := ⟨_, rfl⟩
    have hbr : (if false then yes else no) = ok w := by simpa [no] using hw
    obtain ⟨p, stk, hp, hstk, hstep⟩ :=
      cond_two_success m hrun hpc cond yes no hbody pre second top hs false hc w hbr
    refine ⟨p, stk, w, hp, hstk, ?_, hstep⟩
    rw [decode_word_u8_val 0#u8 w hw]
    simp [hq]

/-- SGT pushes 1 iff the top word is signed-greater than the second. -/
theorem reference_sgt_exact (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 19#u8)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) :
    ∃ p : Usize, ∃ stk : alloc.vec.Vec AddReference.WordBytes, ∃ w : AddReference.WordBytes,
      p.val = m.pc.val + 1 ∧ stk.val = pre ++ [w] ∧
      AddReference.decode w =
        (if (AddReference.decode top).toInt > (AddReference.decode second).toInt then
          (1 : BitVec 256) else 0) ∧
      evm_ref.step m = ok (.Running, {m with pc := p, stack := stk}) := by
  let cond : AddReference.WordBytes → AddReference.WordBytes → RustM Bool :=
    fun second top => evm_ref.words_slt second top
  let yes : RustM AddReference.WordBytes := evm_ref.word_u8 1#u8
  let no : RustM AddReference.WordBytes := evm_ref.word_u8 0#u8
  have hbody : evm_ref.step m = condPushBody cond yes no m := by
    simp [evm_ref.step, hrun, core.cmp.PartialEq.ne.default,
      Status.Insts.CoreCmpPartialEqStatus.eq, alloc.vec.Vec.len,
      rust_primitives.sequence.seq_len, UScalar.le_equiv, Nat.not_le.mpr hpc,
      code_index _ _ hpc, hop, condPushBody, cond, yes, no]
    rfl
  have hwl := words_slt_agrees second top
  by_cases hq : (AddReference.decode top).toInt > (AddReference.decode second).toInt
  · have hq' : (AddReference.decode second).toInt < (AddReference.decode top).toInt := hq
    have hc : cond second top = ok true := by
      simp only [cond]
      rw [hwl]
      simp [hq']
    obtain ⟨w, hw⟩ : ∃ w, evm_ref.word_u8 1#u8 = ok w := ⟨_, rfl⟩
    have hbr : (if true then yes else no) = ok w := by simpa [yes] using hw
    obtain ⟨p, stk, hp, hstk, hstep⟩ :=
      cond_two_success m hrun hpc cond yes no hbody pre second top hs true hc w hbr
    refine ⟨p, stk, w, hp, hstk, ?_, hstep⟩
    rw [decode_word_u8_val 1#u8 w hw]
    simp [hq]
  · have hq' : ¬ (AddReference.decode second).toInt < (AddReference.decode top).toInt := hq
    have hc : cond second top = ok false := by
      simp only [cond]
      rw [hwl]
      simp [hq']
    obtain ⟨w, hw⟩ : ∃ w, evm_ref.word_u8 0#u8 = ok w := ⟨_, rfl⟩
    have hbr : (if false then yes else no) = ok w := by simpa [no] using hw
    obtain ⟨p, stk, hp, hstk, hstep⟩ :=
      cond_two_success m hrun hpc cond yes no hbody pre second top hs false hc w hbr
    refine ⟨p, stk, w, hp, hstk, ?_, hstep⟩
    rw [decode_word_u8_val 0#u8 w hw]
    simp [hq]

/-- EQ: compare two words and push the Boolean result as a word. -/
theorem reference_eq_exact (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 20#u8)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) :
    ∃ p : Usize, ∃ stk : alloc.vec.Vec AddReference.WordBytes, ∃ w : AddReference.WordBytes,
      p.val = m.pc.val + 1 ∧ stk.val = pre ++ [w] ∧
      AddReference.decode w =
        (if AddReference.decode second = AddReference.decode top then (1 : BitVec 256) else 0) ∧
      evm_ref.step m = ok (.Running, {m with pc := p, stack := stk}) := by
  let cond : AddReference.WordBytes → AddReference.WordBytes → RustM Bool :=
    fun second top => evm_ref.words_equal second top
  let yes : RustM AddReference.WordBytes := evm_ref.word_u8 1#u8
  let no : RustM AddReference.WordBytes := evm_ref.word_u8 0#u8
  have hbody : evm_ref.step m = condPushBody cond yes no m := by
    simp [evm_ref.step, hrun, core.cmp.PartialEq.ne.default,
      Status.Insts.CoreCmpPartialEqStatus.eq, alloc.vec.Vec.len,
      rust_primitives.sequence.seq_len, UScalar.le_equiv, Nat.not_le.mpr hpc,
      code_index _ _ hpc, hop, condPushBody, cond, yes, no]
    rfl
  have hwe := words_equal_agrees second top
  by_cases hq : AddReference.decode second = AddReference.decode top
  · have hc : cond second top = ok true := by
      simp only [cond]
      rw [hwe]
      simp [hq]
    obtain ⟨w, hw⟩ : ∃ w, evm_ref.word_u8 1#u8 = ok w := ⟨_, rfl⟩
    have hbr : (if true then yes else no) = ok w := by simpa [yes] using hw
    obtain ⟨p, stk, hp, hstk, hstep⟩ :=
      cond_two_success m hrun hpc cond yes no hbody pre second top hs true hc w hbr
    refine ⟨p, stk, w, hp, hstk, ?_, hstep⟩
    rw [decode_word_u8_val 1#u8 w hw]
    simp [hq]
  · have hc : cond second top = ok false := by
      simp only [cond]
      rw [hwe]
      simp [hq]
    obtain ⟨w, hw⟩ : ∃ w, evm_ref.word_u8 0#u8 = ok w := ⟨_, rfl⟩
    have hbr : (if false then yes else no) = ok w := by simpa [no] using hw
    obtain ⟨p, stk, hp, hstk, hstep⟩ :=
      cond_two_success m hrun hpc cond yes no hbody pre second top hs false hc w hbr
    refine ⟨p, stk, w, hp, hstk, ?_, hstep⟩
    rw [decode_word_u8_val 0#u8 w hw]
    simp [hq]

/-- ISZERO: replace a word by one iff it is zero. -/
theorem reference_iszero_exact (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 21#u8)
    (pre : List AddReference.WordBytes) (a : AddReference.WordBytes)
    (hs : m.stack.val = pre ++ [a]) :
    ∃ p : Usize, ∃ stk : alloc.vec.Vec AddReference.WordBytes, ∃ w : AddReference.WordBytes,
      p.val = m.pc.val + 1 ∧ stk.val = pre ++ [w] ∧
      AddReference.decode w =
        (if AddReference.decode a = 0 then (1 : BitVec 256) else 0) ∧
      evm_ref.step m = ok (.Running, {m with pc := p, stack := stk}) := by
  let cond : AddReference.WordBytes → RustM Bool := fun a => evm_ref.word_iszero a
  let yes : RustM AddReference.WordBytes := evm_ref.word_u8 1#u8
  let no : RustM AddReference.WordBytes := evm_ref.word_u8 0#u8
  have hbody : evm_ref.step m = unaryCondBody cond yes no m := by
    simp [evm_ref.step, hrun, core.cmp.PartialEq.ne.default,
      Status.Insts.CoreCmpPartialEqStatus.eq, alloc.vec.Vec.len,
      rust_primitives.sequence.seq_len, UScalar.le_equiv, Nat.not_le.mpr hpc,
      code_index _ _ hpc, hop, unaryCondBody, cond, yes, no]
    rfl
  have hwi := word_iszero_agrees a
  by_cases hq : AddReference.decode a = 0
  · have hc : cond a = ok true := by
      simp only [cond]
      rw [hwi]
      simp [hq]
    obtain ⟨w, hw⟩ : ∃ w, evm_ref.word_u8 1#u8 = ok w := ⟨_, rfl⟩
    have hbr : (if true then yes else no) = ok w := by simpa [yes] using hw
    obtain ⟨p, stk, hp, hstk, hstep⟩ :=
      cond_one_success m hrun hpc cond yes no hbody pre a hs true hc w hbr
    refine ⟨p, stk, w, hp, hstk, ?_, hstep⟩
    rw [decode_word_u8_val 1#u8 w hw]
    simp [hq]
  · have hc : cond a = ok false := by
      simp only [cond]
      rw [hwi]
      simp only [hq, decide_false]
    obtain ⟨w, hw⟩ : ∃ w, evm_ref.word_u8 0#u8 = ok w := ⟨_, rfl⟩
    have hbr : (if false then yes else no) = ok w := by simpa [no] using hw
    obtain ⟨p, stk, hp, hstk, hstep⟩ :=
      cond_one_success m hrun hpc cond yes no hbody pre a hs false hc w hbr
    refine ⟨p, stk, w, hp, hstk, ?_, hstep⟩
    rw [decode_word_u8_val 0#u8 w hw]
    have h0 : (0#u8).val = 0 := by decide
    rw [h0]
    rw [ite_eq_right hq]
    decide

/-- XOR with two operands replaces the stack suffix and advances one byte. -/
theorem reference_xor_exact (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 24#u8)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) :
    ∃ p : Usize, ∃ stk : alloc.vec.Vec AddReference.WordBytes, ∃ w : AddReference.WordBytes,
      p.val = m.pc.val + 1 ∧ stk.val = pre ++ [w] ∧
      AddReference.decode w = AddReference.decode second ^^^ AddReference.decode top ∧
      evm_ref.xor_word second top = ok w ∧
      evm_ref.step m = ok (.Running, { m with pc := p, stack := stk }) := by
  have hbody : evm_ref.step m = binaryBody evm_ref.xor_word m := by
    simp [evm_ref.step, hrun, core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq,
      alloc.vec.Vec.len, rust_primitives.sequence.seq_len, UScalar.le_equiv,
      Nat.not_le.mpr hpc, code_index _ _ hpc, hop]
    rfl
  obtain ⟨w, hw, hv⟩ := XorReference.xor_word_word second top
  obtain ⟨p, stk, hp, hstk, hstep⟩ := binary_success m hrun hpc _ hbody pre second top w hs hw
  exact ⟨p, stk, w, hp, hstk, hv, hw, hstep⟩

private def unaryBody (op : AddReference.WordBytes → RustM AddReference.WordBytes)
    (m : Machine) : RustM (Status × Machine) := do
  let (r, m₁) ← evm_ref.pop m
  match r with
  | .Ok a => do
    let w ← op a
    let t ← evm_ref.push m₁ w
    let p ← t.pc + 1#usize
    ok (t.status, {t with pc := p})
  | .Err _ => ok (.Underflow, {m₁ with status := .Underflow})

private theorem unary_success (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length)
    (op : AddReference.WordBytes → RustM AddReference.WordBytes)
    (hbody : evm_ref.step m = unaryBody op m)
    (pre : List AddReference.WordBytes) (a w : AddReference.WordBytes)
    (hs : m.stack.val = pre ++ [a]) (hw : op a = ok w) :
    ∃ p : Usize, ∃ stk : alloc.vec.Vec AddReference.WordBytes,
      p.val = m.pc.val + 1 ∧ stk.val = pre ++ [w] ∧
      evm_ref.step m = ok (.Running, {m with pc := p, stack := stk}) := by
  obtain ⟨st₁, hst₁, hpop⟩ := pop_last m pre a hs
  have hlim := m.code.property
  obtain ⟨p, hp, hpv⟩ := pc_add m.pc 1#usize (by scalar_tac)
  have hcap : pre.length + 1 ≤ Usize.max := by
    have hm := m.stack.property
    simp [hs] at hm
    omega
  let stk : alloc.vec.Vec AddReference.WordBytes := Slice.from (pre ++ [w]) (by simpa using hcap)
  have hpush : evm_ref.push {m with stack := st₁} w = ok {m with stack := stk} := by
    simp [evm_ref.push, alloc.vec.Vec.push, rust_primitives.sequence.seq_push, hst₁, hcap, stk]
    erw [Aeneas.Std.bind_ok]
  refine ⟨p, stk, by simpa using hpv, Slice.from_val _ _, ?_⟩
  simp only [hrun] at hpop hpush
  rw [hbody]
  simp [unaryBody, hpop, hw, hpush, hp, hrun]

/-- NOT replaces its operand by its 256-bit bitwise complement. -/
theorem reference_not_exact (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 25#u8)
    (pre : List AddReference.WordBytes) (a : AddReference.WordBytes)
    (hs : m.stack.val = pre ++ [a]) :
    ∃ p : Usize, ∃ stk : alloc.vec.Vec AddReference.WordBytes, ∃ w : AddReference.WordBytes,
      p.val = m.pc.val + 1 ∧ stk.val = pre ++ [w] ∧
      AddReference.decode w = ~~~AddReference.decode a ∧
      evm_ref.step m = ok (.Running, {m with pc := p, stack := stk}) := by
  have hbody : evm_ref.step m = unaryBody
      (fun a => do let ones ← evm_ref.ONES; evm_ref.xor_word a ones) m := by
    simp [evm_ref.step, hrun, core.cmp.PartialEq.ne.default,
      Status.Insts.CoreCmpPartialEqStatus.eq, alloc.vec.Vec.len,
      rust_primitives.sequence.seq_len, UScalar.le_equiv, Nat.not_le.mpr hpc,
      code_index _ _ hpc, hop, unaryBody]
    rfl
  let ones : AddReference.WordBytes := Aeneas.Std.Array.repeat 32#usize 255#u8
  obtain ⟨w, hw, hv⟩ := XorReference.xor_word_word a ones
  have hop' : (do let o ← evm_ref.ONES; evm_ref.xor_word a o) = ok w := by
    rw [ones_value]
    exact (Aeneas.Std.bind_ok ones _).trans hw
  obtain ⟨p, stk, hp, hstk, hstep⟩ := unary_success m hrun hpc _ hbody pre a w hs hop'
  exact ⟨p, stk, w, hp, hstk, hv.trans (by rw [ones_decode, xor_allOnes]), hstep⟩

theorem reference_add (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 1#u8)
    (pre : List AddReference.WordBytes) (second top : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [second]) ++ [top]) :
    ∃ p : Usize, ∃ stk : alloc.vec.Vec AddReference.WordBytes, ∃ w : AddReference.WordBytes,
      p.val = m.pc.val + 1 ∧ stk.val = pre ++ [w] ∧
      AddReference.decode w = AddReference.decode second + AddReference.decode top ∧
      evm_ref.step m = ok (.Running, { m with pc := p, stack := stk }) := by
  obtain ⟨p, stk, w, hp, hs, hw, _, he⟩ := reference_add_exact m hrun hpc hop pre second top hs
  exact ⟨p, stk, w, hp, hs, hw, he⟩

private abbrev byteIter := core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT U8
private abbrev nonzeroByte := evm_ref.step.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool

private theorem any_nonzero {F : Type} (f : core.ops.function.FnMut F U8 Bool)
    (hf : ∀ x b, f.call_mut x b = ok (b != 0#u8, x)) (x : F) (it : core.slice.iter.Iter U8) :
    ∃ tail, core.iter.traits.iterator.iter_any_loop byteIter f it x =
      ok (it.val.any (fun b => b != 0#u8), tail) := by
  unfold core.iter.traits.iterator.iter_any_loop
  rw [Aeneas.Std.loop.eq_1]
  cases h : it.val with
  | nil =>
    refine ⟨it, ?_⟩
    simp [core.iter.traits.iterator.iter_any_loop.body,
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
      rust_primitives.sequence.seq_len, UScalar.eq_equiv, h]
  | cons b bs =>
    have hc := it.property
    rw [h, List.length_cons] at hc
    let rest : core.slice.iter.Iter U8 := Slice.from bs (by omega)
    have hr : rest.val = bs := Slice.from_val _ _
    have hn : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next it =
        ok (.Some b, rest) := by
      simp [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
        rust_primitives.sequence.seq_len, rust_primitives.sequence.seq_remove, UScalar.eq_equiv, h, rest]
      rfl
    by_cases hb : b = 0#u8
    · obtain ⟨tail, ht⟩ := any_nonzero f hf x rest
      refine ⟨tail, ?_⟩
      subst b
      simpa [h, hr, core.iter.traits.iterator.iter_any_loop.body, hn,
        hf,
        core.iter.traits.iterator.iter_any_loop] using ht
    · refine ⟨rest, ?_⟩
      have hbv : b.val ≠ 0 := fun he => hb (UScalar.eq_of_val_eq he)
      simp [hb, hbv, core.iter.traits.iterator.iter_any_loop.body, hn,
        hf]
termination_by it.val.length
decreasing_by rw [hr, h]; simp

def targetLow (word : AddReference.WordBytes) : U32 :=
  Aeneas.Std.core.num.U32.from_be_bytes (Array.make 4#usize
    [word.val[28]'(by simp), word.val[29]'(by simp), word.val[30]'(by simp), word.val[31]'(by simp)])

/-- The decoder rejects nonzero high bytes and reads the low four in big-endian order. -/
theorem target_decode (word : AddReference.WordBytes) :
    evm_ref.dest_index word = (if (word.val.take 28).any (fun b => b != 0#u8) then ok .None
      else ok (.Some (UScalar.cast .Usize (targetLow word)))) := by
  have hl : word.val.length = 32 := word.property
  let high : Slice U8 := Slice.from (word.val.take 28) (by scalar_tac)
  have hh : high.val = word.val.take 28 := Slice.from_val _ _
  have hslice : Slice.subslice (Array.to_slice word) ⟨0#usize, 28#usize⟩ = ok high := by
    simp [Slice.subslice, Array.to_slice, List.slice, hl, high]
  have hprefix : core.Array.Insts.CoreOpsIndexIndex.index
      (core.Slice.Insts.CoreOpsIndexIndex
        (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8))
      word { «end» := 28#usize } = ok high := by
    simp [core.Array.Insts.CoreOpsIndexIndex.index, core.array.Array.as_slice,
      rust_primitives.slice.array_as_slice, core.Slice.Insts.CoreOpsIndexIndex.index,
      core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
      rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice, hslice]
  obtain ⟨tail, ha⟩ := any_nonzero
    evm_ref.dest_index.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool
    (fun _ _ => rfl) () high
  unfold evm_ref.dest_index
  simp [hprefix, core.slice.Slice.iter, rust_primitives.sequence.seq_from_slice,
    core.iter.traits.iterator.Iterator.any.default]
  refine (Aeneas.Std.bind_ok _ _).trans ?_
  change (do
    let r ← core.iter.traits.iterator.iter_any_loop byteIter
      evm_ref.dest_index.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool high ()
    _) = _
  rw [ha]
  refine (Aeneas.Std.bind_ok _ _).trans ?_
  rw [hh]
  split <;> rename_i h
  · have hb : (word.val.take 28).any (fun b => b != 0#u8) = true := by simpa using h
    rw [hb]
    rfl
  · have hb : (word.val.take 28).any (fun b => b != 0#u8) = false :=
      Bool.eq_false_of_not_eq_true (by simpa using h)
    simp [hb, targetLow, Array.index_usize, hl,
      core.num.U32.from_be_bytes, rust_primitives.arithmetic.from_be_bytes_u32, lift]

/-- With two operands, the extracted JUMPI first removes the destination
and condition. The target decoder is used only for a nonzero condition. -/
theorem reference_jumpi (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 87#u8)
    (pre : List AddReference.WordBytes) (cond dest : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [cond]) ++ [dest]) :
    ∃ (stk : alloc.vec.Vec AddReference.WordBytes) (next : Usize),
      stk.val = pre ∧ next.val = m.pc.val + 1 ∧
      evm_ref.step m = (do
        let base := {m with stack := stk}
        if cond.val.any (fun b => b != 0#u8) then
          let target ← evm_ref.dest_index dest
          match target with
          | .None => ok (.Invalid, {base with status := .Invalid})
          | .Some p =>
            let valid ← evm_ref.is_jumpdest m.code p
            if valid then ok (.Running, {base with pc := p})
            else ok (.Invalid, {base with status := .Invalid})
        else ok (.Running, {base with pc := next})) := by
  obtain ⟨st₁, hst₁, hp₁⟩ := pop_last m (pre ++ [cond]) dest hs
  obtain ⟨st₂, hst₂, hp₂⟩ := pop_last {m with stack := st₁} pre cond hst₁
  have hcap := m.code.property
  obtain ⟨next, hnext, hn⟩ := pc_add m.pc 1#usize (by scalar_tac)
  obtain ⟨tail, hscan⟩ := any_nonzero nonzeroByte (fun _ _ => rfl) () (Array.to_slice cond)
  refine ⟨st₂, next, hst₂, by simpa using hn, ?_⟩
  simp only [hrun] at hp₂
  unfold evm_ref.step
  simp [hrun, core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq,
    alloc.vec.Vec.len, rust_primitives.sequence.seq_len, UScalar.le_equiv,
    Nat.not_le.mpr hpc, code_index _ _ hpc, hop]
  change (do
    let (r, m₁) ← evm_ref.pop m
    let (r', m₂) ← evm_ref.pop m₁
    match r with
    | .Ok d =>
      match r' with
      | .Ok c => do
        let sl ← core.array.Array.as_slice c
        let it ← core.slice.Slice.iter sl
        let (nonzero, _) ← core.iter.traits.iterator.iter_any_loop byteIter nonzeroByte it ()
        if nonzero then
          let target ← evm_ref.dest_index d
          match target with
          | .None => ok (Status.Invalid, {m₂ with status := .Invalid})
          | .Some p => do
            let code ← alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref m₂.code
            let valid ← evm_ref.is_jumpdest code p
            if valid then ok (m₂.status, {m₂ with pc := p})
            else ok (.Invalid, {m₂ with status := .Invalid})
        else
          let p ← m₂.pc + 1#usize
          ok (m₂.status, {m₂ with pc := p})
      | .Err _ => ok (.Underflow, {m₂ with status := .Underflow})
    | .Err _ => ok (.Underflow, {m₂ with status := .Underflow})) = _
  simp [hp₁, hp₂, core.array.Array.as_slice, rust_primitives.slice.array_as_slice,
    core.slice.Slice.iter, rust_primitives.sequence.seq_from_slice, hnext, hrun,
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
    rust_primitives.sequence.seq_to_slice]
  refine (Aeneas.Std.bind_ok _ _).trans ?_
  change (do
    let result ← core.iter.traits.iterator.iter_any_loop byteIter nonzeroByte (Array.to_slice cond) ()
    _) = _
  rw [hscan]
  refine (Aeneas.Std.bind_ok _ _).trans ?_
  simp [Array.to_slice]
  split <;> rename_i h
  · congr 1
    funext target
    cases target
    · rfl
    · exact Aeneas.Std.bind_ok _ _
  · rfl

/-- JUMP removes one destination and either transfers control to a validated
instruction-start JUMPDEST or returns `Invalid`. -/
theorem reference_jump (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 86#u8)
    (pre : List AddReference.WordBytes) (dest : AddReference.WordBytes)
    (hs : m.stack.val = pre ++ [dest]) :
    ∃ stk : alloc.vec.Vec AddReference.WordBytes, stk.val = pre ∧
      evm_ref.step m = (do
        let base := {m with stack := stk}
        let target ← evm_ref.dest_index dest
        match target with
        | .None => ok (.Invalid, {base with status := .Invalid})
        | .Some p =>
          let code ← alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref base.code
          let valid ← evm_ref.is_jumpdest code p
          if valid then ok (.Running, {base with pc := p})
          else ok (.Invalid, {base with status := .Invalid})) := by
  obtain ⟨stk, hstk, hpop⟩ := pop_last m pre dest hs
  simp only [hrun] at hpop
  refine ⟨stk, hstk, ?_⟩
  unfold evm_ref.step
  simp [hrun, core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq,
    alloc.vec.Vec.len, rust_primitives.sequence.seq_len, UScalar.le_equiv,
    Nat.not_le.mpr hpc, code_index _ _ hpc, hop]
  change (do
    let (r, m1) ← evm_ref.pop m
    match r with
    | .Ok d => do
      let target ← evm_ref.dest_index d
      match target with
      | .None => ok (Status.Invalid, {m1 with status := Status.Invalid})
      | .Some p => do
        let code ← alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref m1.code
        let valid ← evm_ref.is_jumpdest code p
        if valid then ok (m1.status, {m1 with pc := p})
        else ok (Status.Invalid, {m1 with status := Status.Invalid})
    | .Err _ => ok (Status.Underflow, {m1 with status := Status.Underflow})) = _
  simp [hpop, alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
    rust_primitives.sequence.seq_to_slice]
  have htotal := target_decode dest
  split at htotal <;> rename_i hhigh
  · rw [htotal]
    simp [bind_ok]
  · rw [htotal]
    simp [bind_ok]
    rfl

/-- JUMP's accepted target yields a concrete running step. -/
theorem reference_jump_valid (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 86#u8)
    (pre : List AddReference.WordBytes) (dest : AddReference.WordBytes) (target : Usize)
    (hs : m.stack.val = pre ++ [dest])
    (hd : evm_ref.dest_index dest = ok (.Some target))
    (ht : evm_ref.is_jumpdest m.code target = ok true) :
    ∃ stk : alloc.vec.Vec AddReference.WordBytes, stk.val = pre ∧
      evm_ref.step m = ok (.Running, {m with stack := stk, pc := target}) := by
  obtain ⟨stk, hstk, hstep⟩ := reference_jump m hrun hpc hop pre dest hs
  refine ⟨stk, hstk, hstep.trans ?_⟩
  rw [hd]
  refine (Aeneas.Std.bind_ok _ _).trans ?_
  simp [CoreModels.alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref,
    CoreModels.alloc.vec.Vec.as_slice, CoreModels.rust_primitives.sequence.seq_to_slice]
  refine (Aeneas.Std.bind_ok _ _).trans ?_
  simp [ht]

/-- JUMP's invalid target yields a concrete invalid step. -/
theorem reference_jump_invalid_target (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 86#u8)
    (pre : List AddReference.WordBytes) (dest : AddReference.WordBytes) (target : Usize)
    (hs : m.stack.val = pre ++ [dest])
    (hd : evm_ref.dest_index dest = ok (.Some target))
    (ht : evm_ref.is_jumpdest m.code target = ok false) :
    ∃ stk : alloc.vec.Vec AddReference.WordBytes, stk.val = pre ∧
      evm_ref.step m = ok (.Invalid, {m with stack := stk, status := .Invalid}) := by
  obtain ⟨stk, hstk, hstep⟩ := reference_jump m hrun hpc hop pre dest hs
  refine ⟨stk, hstk, hstep.trans ?_⟩
  rw [hd]
  refine (Aeneas.Std.bind_ok _ _).trans ?_
  simp [CoreModels.alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref,
    CoreModels.alloc.vec.Vec.as_slice, CoreModels.rust_primitives.sequence.seq_to_slice]
  refine (Aeneas.Std.bind_ok _ _).trans ?_
  simp [ht]

/-- An oversized JUMP destination is rejected without a jump-table lookup. -/
theorem reference_jump_oversized (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 86#u8)
    (pre : List AddReference.WordBytes) (dest : AddReference.WordBytes)
    (hs : m.stack.val = pre ++ [dest])
    (hd : evm_ref.dest_index dest = ok .None) :
    ∃ stk : alloc.vec.Vec AddReference.WordBytes, stk.val = pre ∧
      evm_ref.step m = ok (.Invalid, {m with stack := stk, status := .Invalid}) := by
  obtain ⟨stk, hstk, hstep⟩ := reference_jump m hrun hpc hop pre dest hs
  refine ⟨stk, hstk, hstep.trans ?_⟩
  simp [hd]

set_option maxHeartbeats 1000000 in
/-- A plain-index read helper keeps the decoder's cast chain out of the
simplifier; `byte_word_result` only supplies the numeric bound. -/
private theorem index_usize_ok (a : AddReference.WordBytes) (i : Usize)
    (hbl : i.val < a.val.length) :
    ∃ x, a.index_usize i = ok x :=
  ⟨a.val[i.val]'hbl, by
    simp [Aeneas.Std.Array.index_usize, List.getElem?_eq_getElem hbl]⟩

/-- BYTE returns a concrete result for every index, including oversized indices.
The decoded index stays opaque so this proof never unfolds the decoder's
nested casts; the model-side arithmetic is a separate theorem. -/
theorem byte_word_result (index a : AddReference.WordBytes) :
    ∃ w : AddReference.WordBytes, evm_ref.byte_word index a = ok w := by
  unfold evm_ref.byte_word
  rw [target_decode index]
  split <;> rename_i hhigh
  · simp only [bind_ok]
    exact ⟨_, rfl⟩
  · simp only [bind_ok]
    split <;> rename_i hlt
    · obtain ⟨x, hx⟩ := index_usize_ok a _ (by
        rw [AddReference.size]
        exact (UScalar.lt_equiv _ _).mp hlt)
      obtain ⟨w, hw⟩ : ∃ w : AddReference.WordBytes, evm_ref.word_u8 x = ok w := ⟨_, rfl⟩
      refine ⟨w, ?_⟩
      rw [hx]
      simp only [bind_ok]
      exact hw
    · exact ⟨_, rfl⟩


/-- BYTE replaces an index and source word by the selected big-endian byte. -/
theorem reference_byte_exact (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 26#u8)
    (pre : List AddReference.WordBytes) (a index : AddReference.WordBytes)
    (hs : m.stack.val = (pre ++ [a]) ++ [index]) :
    ∃ p : Usize, ∃ stk : alloc.vec.Vec AddReference.WordBytes, ∃ w : AddReference.WordBytes,
      p.val = m.pc.val + 1 ∧ stk.val = pre ++ [w] ∧
      evm_ref.byte_word index a = ok w ∧
      evm_ref.step m = ok (.Running, {m with pc := p, stack := stk}) := by
  have hbody : evm_ref.step m = binaryBody (fun a index => evm_ref.byte_word index a) m := by
    simp [evm_ref.step, hrun, core.cmp.PartialEq.ne.default,
      Status.Insts.CoreCmpPartialEqStatus.eq, alloc.vec.Vec.len,
      rust_primitives.sequence.seq_len, UScalar.le_equiv, Nat.not_le.mpr hpc,
      code_index _ _ hpc, hop]
    rfl
  obtain ⟨w, hw⟩ := byte_word_result index a
  obtain ⟨p, stk, hp, hstk, hstep⟩ := binary_success m hrun hpc _ hbody pre a index w hs hw
  exact ⟨p, stk, w, hp, hstk, hw, hstep⟩

/-- An empty NOT stack underflows without computing a complement. -/
theorem reference_not_underflow (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 25#u8)
    (hs : m.stack.val = []) :
    evm_ref.step m = ok (.Underflow, {m with status := .Underflow}) := by
  have hp : evm_ref.pop m = ok (.Err .Underflow, m) := by
    simp [evm_ref.pop, alloc.vec.Vec.pop, rust_primitives.sequence.seq_len, hs,
      core.option.Option.ok_or]
  simp [evm_ref.step, hrun, core.cmp.PartialEq.ne.default,
    Status.Insts.CoreCmpPartialEqStatus.eq, alloc.vec.Vec.len,
    rust_primitives.sequence.seq_len, UScalar.le_equiv, Nat.not_le.mpr hpc,
    code_index _ _ hpc, hop, hp]
  rfl

/-- An empty ISZERO stack underflows without computing a predicate. -/
theorem reference_iszero_underflow (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 21#u8)
    (hs : m.stack.val = []) :
    evm_ref.step m = ok (.Underflow, {m with status := .Underflow}) := by
  have hp : evm_ref.pop m = ok (.Err .Underflow, m) := by
    simp [evm_ref.pop, alloc.vec.Vec.pop, rust_primitives.sequence.seq_len, hs,
      core.option.Option.ok_or]
  simp [evm_ref.step, hrun, core.cmp.PartialEq.ne.default,
    Status.Insts.CoreCmpPartialEqStatus.eq, alloc.vec.Vec.len,
    rust_primitives.sequence.seq_len, UScalar.le_equiv, Nat.not_le.mpr hpc,
    code_index _ _ hpc, hop, hp]
  rfl

/-- With no destination, JUMP underflows before decoding or checking targets. -/
theorem reference_jump_underflow (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 86#u8)
    (hs : m.stack.val = []) :
    evm_ref.step m = ok (.Underflow, {m with status := .Underflow}) := by
  have hp : evm_ref.pop m = ok (.Err .Underflow, m) := by
    simp [evm_ref.pop, alloc.vec.Vec.pop, rust_primitives.sequence.seq_len, hs,
      core.option.Option.ok_or]
  simp [evm_ref.step, hrun, core.cmp.PartialEq.ne.default,
    Status.Insts.CoreCmpPartialEqStatus.eq, alloc.vec.Vec.len,
    rust_primitives.sequence.seq_len, UScalar.le_equiv, Nat.not_le.mpr hpc,
    code_index _ _ hpc, hop, hp]
  rfl

private theorem pop_empty (m : Machine) (hs : m.stack.val = []) :
    evm_ref.pop m = ok (.Err .Underflow, m) := by
  simp [evm_ref.pop, alloc.vec.Vec.pop, rust_primitives.sequence.seq_len, hs,
    core.option.Option.ok_or]

set_option maxHeartbeats 1000000 in
/-- Underflow of a two-operand opcode (empty or one-element stack): the
reference consumes the lone operand, leaves the PC unchanged, and reports
`Underflow`. The opcode predicate is a flat disjunction so adding an opcode
does not change existing proofs. -/
private theorem two_pop_underflow (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 1#u8 ∨ m.code.val[m.pc.val] = 87#u8 ∨
      m.code.val[m.pc.val] = 2#u8 ∨ m.code.val[m.pc.val] = 3#u8 ∨
      m.code.val[m.pc.val] = 24#u8 ∨ m.code.val[m.pc.val] = 26#u8 ∨
      m.code.val[m.pc.val] = 20#u8 ∨ m.code.val[m.pc.val] = 22#u8 ∨
      m.code.val[m.pc.val] = 23#u8 ∨ m.code.val[m.pc.val] = 16#u8 ∨
      m.code.val[m.pc.val] = 17#u8 ∨ m.code.val[m.pc.val] = 18#u8 ∨
      m.code.val[m.pc.val] = 19#u8 ∨ m.code.val[m.pc.val] = 11#u8)
    (hs : m.stack.val.length < 2) :
    ∃ stk : alloc.vec.Vec AddReference.WordBytes, stk.val = [] ∧
      evm_ref.step m = ok (.Underflow, {m with stack := stk, status := .Underflow}) := by
  cases he : m.stack.val with
  | nil =>
    refine ⟨m.stack, he, ?_⟩
    have hp := pop_empty m he
    rcases hop with hop | hop | hop | hop | hop | hop | hop | hop | hop | hop | hop | hop | hop | hop <;>
      (simp [evm_ref.step, hrun, core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq,
        alloc.vec.Vec.len, rust_primitives.sequence.seq_len, UScalar.le_equiv,
        Nat.not_le.mpr hpc, code_index _ _ hpc, hop, hp]; rfl)
  | cons top rest =>
    have hl : rest.length + 1 < 2 := by simpa only [he, List.length_cons] using hs
    have hr : rest = [] := List.length_eq_zero_iff.mp (by omega)
    subst rest
    obtain ⟨stk, hstk, hp⟩ := pop_last m [] top (by simpa using he)
    have hp₂ := pop_empty {m with stack := stk} hstk
    simp only [hrun] at hp₂
    refine ⟨stk, hstk, ?_⟩
    rcases hop with hop | hop | hop | hop | hop | hop | hop | hop | hop | hop | hop | hop | hop | hop <;>
      (simp [evm_ref.step, hrun, core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq,
        alloc.vec.Vec.len, rust_primitives.sequence.seq_len, UScalar.le_equiv,
        Nat.not_le.mpr hpc, code_index _ _ hpc, hop, hp, hp₂]; rfl)

/-- ADD and JUMPI leave an empty stack and the original PC on underflow. -/
theorem reference_two_pop_underflow (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 1#u8 ∨ m.code.val[m.pc.val] = 87#u8)
    (hs : m.stack.val.length < 2) :
    ∃ stk : alloc.vec.Vec AddReference.WordBytes, stk.val = [] ∧
      evm_ref.step m = ok (.Underflow, {m with stack := stk, status := .Underflow}) := by
  rcases hop with h | h
  · exact two_pop_underflow m hrun hpc (Or.inl h) hs
  · exact two_pop_underflow m hrun hpc (Or.inr (Or.inl h)) hs

/-- MUL underflow leaves the reference PC unchanged and consumes a lone operand. -/
theorem reference_mul_underflow (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 2#u8)
    (hs : m.stack.val.length < 2) :
    ∃ stk : alloc.vec.Vec AddReference.WordBytes, stk.val = [] ∧
      evm_ref.step m = ok (.Underflow, {m with stack := stk, status := .Underflow}) :=
  two_pop_underflow m hrun hpc (Or.inr (Or.inr (Or.inl hop))) hs

/-- SUB underflow leaves the reference PC unchanged and consumes a lone operand. -/
theorem reference_sub_underflow (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 3#u8)
    (hs : m.stack.val.length < 2) :
    ∃ stk : alloc.vec.Vec AddReference.WordBytes, stk.val = [] ∧
      evm_ref.step m = ok (.Underflow, {m with stack := stk, status := .Underflow}) :=
  two_pop_underflow m hrun hpc (Or.inr (Or.inr (Or.inr (Or.inl hop)))) hs

/-- XOR underflow leaves the reference PC unchanged and consumes a lone operand. -/
theorem reference_xor_underflow (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 24#u8)
    (hs : m.stack.val.length < 2) :
    ∃ stk : alloc.vec.Vec AddReference.WordBytes, stk.val = [] ∧
      evm_ref.step m = ok (.Underflow, {m with stack := stk, status := .Underflow}) :=
  two_pop_underflow m hrun hpc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hop))))) hs

/-- BYTE underflow leaves the reference PC unchanged and consumes a lone operand. -/
theorem reference_byte_underflow (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 26#u8)
    (hs : m.stack.val.length < 2) :
    ∃ stk : alloc.vec.Vec AddReference.WordBytes, stk.val = [] ∧
      evm_ref.step m = ok (.Underflow, {m with stack := stk, status := .Underflow}) :=
  two_pop_underflow m hrun hpc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hop)))))) hs

/-- EQ underflow leaves the reference PC unchanged and consumes a lone operand. -/
theorem reference_eq_underflow (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 20#u8)
    (hs : m.stack.val.length < 2) :
    ∃ stk : alloc.vec.Vec AddReference.WordBytes, stk.val = [] ∧
      evm_ref.step m = ok (.Underflow, {m with stack := stk, status := .Underflow}) :=
  two_pop_underflow m hrun hpc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hop))))))) hs

/-- AND underflow leaves the reference PC unchanged and consumes a lone operand. -/
theorem reference_and_underflow (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 22#u8)
    (hs : m.stack.val.length < 2) :
    ∃ stk : alloc.vec.Vec AddReference.WordBytes, stk.val = [] ∧
      evm_ref.step m = ok (.Underflow, {m with stack := stk, status := .Underflow}) :=
  two_pop_underflow m hrun hpc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hop)))))))) hs

/-- OR underflow leaves the reference PC unchanged and consumes a lone operand. -/
theorem reference_or_underflow (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 23#u8)
    (hs : m.stack.val.length < 2) :
    ∃ stk : alloc.vec.Vec AddReference.WordBytes, stk.val = [] ∧
      evm_ref.step m = ok (.Underflow, {m with stack := stk, status := .Underflow}) :=
  two_pop_underflow m hrun hpc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hop))))))))) hs

/-- LT underflow leaves the reference PC unchanged and consumes a lone operand. -/
theorem reference_lt_underflow (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 16#u8)
    (hs : m.stack.val.length < 2) :
    ∃ stk : alloc.vec.Vec AddReference.WordBytes, stk.val = [] ∧
      evm_ref.step m = ok (.Underflow, {m with stack := stk, status := .Underflow}) :=
  two_pop_underflow m hrun hpc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hop)))))))))) hs

/-- GT underflow leaves the reference PC unchanged and consumes a lone operand. -/
theorem reference_gt_underflow (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 17#u8)
    (hs : m.stack.val.length < 2) :
    ∃ stk : alloc.vec.Vec AddReference.WordBytes, stk.val = [] ∧
      evm_ref.step m = ok (.Underflow, {m with stack := stk, status := .Underflow}) :=
  two_pop_underflow m hrun hpc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hop))))))))))) hs

/-- SLT underflow leaves the reference PC unchanged and consumes a lone operand. -/
theorem reference_slt_underflow (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 18#u8)
    (hs : m.stack.val.length < 2) :
    ∃ stk : alloc.vec.Vec AddReference.WordBytes, stk.val = [] ∧
      evm_ref.step m = ok (.Underflow, {m with stack := stk, status := .Underflow}) :=
  two_pop_underflow m hrun hpc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hop)))))))))))) hs

/-- SGT underflow leaves the reference PC unchanged and consumes a lone operand. -/
theorem reference_sgt_underflow (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 19#u8)
    (hs : m.stack.val.length < 2) :
    ∃ stk : alloc.vec.Vec AddReference.WordBytes, stk.val = [] ∧
      evm_ref.step m = ok (.Underflow, {m with stack := stk, status := .Underflow}) :=
  two_pop_underflow m hrun hpc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hop))))))))))))) hs

/-- SIGNEXTEND underflow leaves the reference PC unchanged and consumes a lone operand. -/
theorem reference_signextend_underflow (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 11#u8)
    (hs : m.stack.val.length < 2) :
    ∃ stk : alloc.vec.Vec AddReference.WordBytes, stk.val = [] ∧
      evm_ref.step m = ok (.Underflow, {m with stack := stk, status := .Underflow}) :=
  two_pop_underflow m hrun hpc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hop)))))))))))))) hs

/-- POP discards the top word and advances the reference PC. -/
theorem reference_pop_exact (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 80#u8)
    (pre : List AddReference.WordBytes) (a : AddReference.WordBytes)
    (hs : m.stack.val = pre ++ [a]) :
    ∃ p : Usize, ∃ stk : alloc.vec.Vec AddReference.WordBytes,
      p.val = m.pc.val + 1 ∧ stk.val = pre ∧
      evm_ref.step m = ok (.Running, {m with pc := p, stack := stk}) := by
  obtain ⟨stk, hstk, hpop⟩ := pop_last m pre a hs
  have hlim := m.code.property
  obtain ⟨p, hp, hpv⟩ := pc_add m.pc 1#usize (by scalar_tac)
  refine ⟨p, stk, by simpa using hpv, hstk, ?_⟩
  simp only [hrun] at hpop
  simp [evm_ref.step, hrun, core.cmp.PartialEq.ne.default,
    Status.Insts.CoreCmpPartialEqStatus.eq, alloc.vec.Vec.len,
    rust_primitives.sequence.seq_len, UScalar.le_equiv, Nat.not_le.mpr hpc,
    code_index _ _ hpc, hop, hpop, hp]
  rfl

/-- An empty POP stack underflows without changing the PC. -/
theorem reference_pop_underflow (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 80#u8)
    (hs : m.stack.val = []) :
    evm_ref.step m = ok (.Underflow, {m with status := .Underflow}) := by
  have hp := pop_empty m hs
  simp [evm_ref.step, hrun, core.cmp.PartialEq.ne.default,
    Status.Insts.CoreCmpPartialEqStatus.eq, alloc.vec.Vec.len,
    rust_primitives.sequence.seq_len, UScalar.le_equiv, Nat.not_le.mpr hpc,
    code_index _ _ hpc, hop, hp]
  rfl

/-- SLOAD is the host-callback boundary: the extracted reference does not model
storage, so it returns `Pending` with the machine otherwise unchanged. -/
theorem reference_sload_pending (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 84#u8) :
    evm_ref.step m = ok (.Pending, { m with status := .Pending }) := by
  simp [evm_ref.step, hrun, core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq,
    alloc.vec.Vec.len, rust_primitives.sequence.seq_len, UScalar.le_equiv,
    Nat.not_le.mpr hpc, code_index _ _ hpc, hop]
  rfl

/-- An explicit INVALID byte changes only the reference run status. -/
theorem reference_invalid (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 254#u8) :
    evm_ref.step m = ok (Status.Invalid, { m with status := .Invalid }) := by
  unfold evm_ref.step
  simp [hrun, core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq,
    alloc.vec.Vec.len, rust_primitives.sequence.seq_len, UScalar.le_equiv,
    Nat.not_le.mpr hpc, code_index _ _ hpc, hop]
  rfl

/-- When the extracted dispatch loop has fuel and reaches STOP, it returns
immediately rather than recursing. This is a terminal case, not a loop invariant. -/
theorem reference_loop_stop (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 0#u8)
    (iter next : core.ops.range.Range Usize) (tick : Usize)
    (hfuel : core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
      core.Usize.Insts.CoreIterRangeStep iter = ok (core.option.Option.Some tick, next)) :
    evm_ref.run_loop iter m = ok (Status.Stop, { m with status := .Stop }) := by
  unfold evm_ref.run_loop
  rw [Aeneas.Std.loop.eq_1]
  have hterminal : Status.Stop.read_discriminant.val ≠ Status.Running.read_discriminant.val := by
    simp [Status.read_discriminant]
  simp [evm_ref.run_loop.body, hfuel, reference_stop m hrun hpc hop,
    core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq, hterminal]

/-- The bounded runner takes its implicit STOP path with a tick available. -/
theorem reference_loop_eof (m : Machine) (hrun : m.status = .Running)
    (hpc : m.code.val.length ≤ m.pc.val)
    (iter next : core.ops.range.Range Usize) (tick : Usize)
    (hfuel : core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
      core.Usize.Insts.CoreIterRangeStep iter = ok (core.option.Option.Some tick, next)) :
    evm_ref.run_loop iter m = ok (.Stop, {m with status := .Stop}) := by
  unfold evm_ref.run_loop
  rw [Aeneas.Std.loop.eq_1]
  have hterminal : Status.Stop.read_discriminant.val ≠ Status.Running.read_discriminant.val := by
    simp [Status.read_discriminant]
  simp [evm_ref.run_loop.body, hfuel, reference_eof m hrun hpc,
    core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq, hterminal]

/-- One nonterminal reference step consumes one loop iteration. -/
theorem reference_loop_continue (m m' : Machine) (hstep : evm_ref.step m = ok (.Running, m'))
    (iter next : core.ops.range.Range Usize) (tick : Usize)
    (hfuel : core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
      core.Usize.Insts.CoreIterRangeStep iter = ok (core.option.Option.Some tick, next)) :
    evm_ref.run_loop iter m = evm_ref.run_loop next m' := by
  unfold evm_ref.run_loop
  rw [Aeneas.Std.loop.eq_1]
  simp [evm_ref.run_loop.body, hfuel, hstep, core.cmp.PartialEq.ne.default,
    Status.Insts.CoreCmpPartialEqStatus.eq]

/-- One-handler agreement from an already-dispatched STOP to halt entry.
This does not cover dispatch, the write to the frame, or the ABI epilogue. -/
theorem stop_agrees (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 0#u8)
    (s : ThumbStop.State) (readWord : BitVec 32 → Option (BitVec 32))
    (poolOffset : BitVec 8) (halt : BitVec 32)
    (hpool : readWord (((s.pc + 2 + 4) &&& 0xfffffffc) + (poolOffset.zeroExtend 32 <<< 2)) =
      some (halt ||| 1)) (halign : halt.getLsbD 0 = false) :
    ∃ t, ThumbStop.stopHandler readWord poolOffset s = some t ∧ t.pc = halt ∧ t.r0 = 0 ∧
      evm_ref.step m = ok (Status.Stop, { m with status := .Stop }) := by
  rw [ThumbStop.stopHandler_correct s readWord poolOffset halt hpool halign]
  exact ⟨_, rfl, rfl, rfl, reference_stop m hrun hpc hop⟩

/-- The handler and the extracted loop agree at the terminal cutpoint.
The firmware status is an ABI value, not a Rust enum discriminant. -/
theorem stop_agrees_with_reference_loop (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 0#u8)
    (s : ThumbStop.State) (readWord : BitVec 32 → Option (BitVec 32))
    (poolOffset : BitVec 8) (halt : BitVec 32)
    (hpool : readWord (((s.pc + 2 + 4) &&& 0xfffffffc) + (poolOffset.zeroExtend 32 <<< 2)) =
      some (halt ||| 1)) (halign : halt.getLsbD 0 = false)
    (iter next : core.ops.range.Range Usize) (tick : Usize)
    (hfuel : core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
      core.Usize.Insts.CoreIterRangeStep iter = ok (core.option.Option.Some tick, next)) :
    ∃ t, ThumbStop.stopHandler readWord poolOffset s = some t ∧ t.pc = halt ∧
      t.r0.toNat = picoevm.ST_OK ∧
      evm_ref.run_loop iter m = ok (Status.Stop, { m with status := .Stop }) := by
  obtain ⟨t, hstep, hhalt, hstatus, _⟩ :=
    stop_agrees m hrun hpc hop s readWord poolOffset halt hpool halign
  exact ⟨t, hstep, hhalt, by simp [hstatus, picoevm.ST_OK],
    reference_loop_stop m hrun hpc hop iter next tick hfuel⟩

/-- Explicit INVALID agrees with `op_invalid` after dispatch. This does not
cover the special sentinel check performed before interpreter entry. -/
theorem invalid_agrees (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 254#u8)
    (s : ThumbStop.State) (readWord : BitVec 32 → Option (BitVec 32))
    (poolOffset : BitVec 8) (halt : BitVec 32)
    (hpool : readWord (((s.pc + 2 + 4) &&& 0xfffffffc) + (poolOffset.zeroExtend 32 <<< 2)) =
      some (halt ||| 1)) (halign : halt.getLsbD 0 = false) :
    ∃ t, ThumbStop.invalidHandler readWord poolOffset s = some t ∧ t.pc = halt ∧ t.r0 = 2 ∧
      evm_ref.step m = ok (Status.Invalid, { m with status := .Invalid }) := by
  change ∃ t, ThumbStop.haltHandler 2 readWord poolOffset s = some t ∧ _
  rw [ThumbStop.haltHandler_correct 2 s readWord poolOffset halt hpool halign]
  exact ⟨_, rfl, rfl, rfl, reference_invalid m hrun hpc hop⟩

/-- Compose the already-dispatched STOP with the halt epilogue. The stack
layout, literal pool and dispatch are preconditions, not proved here. -/
theorem stop_returns (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 0#u8)
    (s : ThumbStop.State) (poolOffset : BitVec 8) (halt frame sp : BitVec 32)
    (mem : ThumbReturn.Memory) (saved : ThumbReturn.Saved) (old : BitVec 32)
    (hpool : mem (((s.pc + 2 + 4) &&& 0xfffffffc) + (poolOffset.zeroExtend 32 <<< 2)) =
      some (halt ||| 1)) (halign : halt.getLsbD 0 = false)
    (hwrite : mem (frame + 80) = some old)
    (ha : ThumbReturn.aligned (frame + 80) ∧ ThumbReturn.aligned sp)
    (hs : ThumbReturn.stackMatch mem sp saved)
    (hne : ∀ offset ∈ ([4, 8, 12, 16, 20] : List (BitVec 32)), sp + offset ≠ frame + 80)
    (hthumb : saved.lr.getLsbD 0 = true) :
    ((ThumbStop.stopHandler mem poolOffset s).bind fun t =>
        ThumbReturn.haltReturn t frame sp mem) = some {
      status := 0
      pc := saved.lr &&& 0xfffffffe
      sp := sp + 24
      r4 := saved.r4
      r5 := saved.r5
      r6 := saved.r6
      r7 := saved.r7
      memory := ThumbReturn.writeWord mem (frame + 80) 0 } ∧
    evm_ref.step m = ok (.Stop, { m with status := .Stop }) := by
  refine ⟨?_, reference_stop m hrun hpc hop⟩
  rw [ThumbStop.stopHandler_correct s mem poolOffset halt hpool halign]
  exact ThumbReturn.haltReturn_correct _ frame sp mem saved old hwrite ha hs hne hthumb

/-- Byte-mode STOP from the dispatch tail through ABI return. The theorem
starts after fetch/trace. The literal pools, table entry, and saved registers
are supplied by the caller; their establishment at interpreter entry is not
part of the claim. The frame records the original bytecode PC at offset 84. -/
theorem dispatch_stop_returns (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 0#u8)
    (s : ThumbDispatch.DispatchState) (dOff sOff : BitVec 8)
    (table entry halt sp : BitVec 32) (saved : ThumbReturn.Saved)
    (oldPC oldStatus : BitVec 32)
    (hpcMatch : s.bytePC.toNat = m.pc.val) (hfetched : s.cpu.r0 = 0)
    (hslot : ThumbReturn.aligned (s.frame + 84))
    (hw : s.mem (s.frame + 84) = some oldPC)
    (hdPool : s.mem (((s.cpu.pc + 6 + 4) &&& 0xfffffffc) +
      (dOff.zeroExtend 32 <<< 2)) = some table)
    (hdSep : ((s.cpu.pc + 6 + 4) &&& 0xfffffffc) +
      (dOff.zeroExtend 32 <<< 2) ≠ s.frame + 84)
    (hentry : s.mem table = some entry) (htableSep : table ≠ s.frame + 84)
    (htableAlign : ThumbReturn.aligned table) (htag : entry.getLsbD 0 = true)
    (hsPool : s.mem ((((entry &&& 0xfffffffe) + 2 + 4) &&& 0xfffffffc) +
      (sOff.zeroExtend 32 <<< 2)) = some (halt ||| 1))
    (hsSep : (((entry &&& 0xfffffffe) + 2 + 4) &&& 0xfffffffc) +
      (sOff.zeroExtend 32 <<< 2) ≠ s.frame + 84)
    (hhalt : halt.getLsbD 0 = false)
    (hstatus : s.mem (s.frame + 80) = some oldStatus)
    (ha : ThumbReturn.aligned (s.frame + 80) ∧ ThumbReturn.aligned sp)
    (hstack : ThumbReturn.stackMatch s.mem sp saved)
    (hstackSep : ∀ offset ∈ ([4, 8, 12, 16, 20] : List (BitVec 32)),
      sp + offset ≠ s.frame + 84 ∧ sp + offset ≠ s.frame + 80)
    (hreturn : saved.lr.getLsbD 0 = true) :
    ∃ ret,
      (do
        let dispatched ← ThumbDispatch.dispatchTail dOff s
        let stopped ← ThumbStop.stopHandler dispatched.mem sOff dispatched.cpu
        ThumbReturn.haltReturn stopped s.frame sp dispatched.mem) = some ret ∧
      ret.status = 0 ∧ ret.pc = saved.lr &&& 0xfffffffe ∧ ret.sp = sp + 24 ∧
      ret.r4 = saved.r4 ∧ ret.r5 = saved.r5 ∧ ret.r6 = saved.r6 ∧ ret.r7 = saved.r7 ∧
      ret.memory (s.frame + 80) = some 0 ∧
      (ret.memory (s.frame + 84)).map BitVec.toNat = some m.pc.val ∧
      evm_ref.step m = ok (.Stop, { m with status := .Stop }) := by
  obtain ⟨d, hd, hdPC, _, hframe, hmem⟩ :=
    ThumbDispatch.dispatchTail_correct s dOff table entry oldPC hslot hw hdPool hdSep
      (by simpa [hfetched] using hentry) (by simpa [hfetched] using htableSep)
      (by simpa [hfetched] using htableAlign) htag
  have hfwd : s.frame + (80 : BitVec 32) ≠ s.frame + 84 := by
    intro heq
    have he := congrArg (· - s.frame) heq
    simp at he
  have hpool' : d.mem (((d.cpu.pc + 2 + 4) &&& 0xfffffffc) +
      (sOff.zeroExtend 32 <<< 2)) = some (halt ||| 1) := by
    rw [hdPC]
    erw [hmem _ hsSep]
    exact hsPool
  have hs' : ThumbReturn.stackMatch d.mem sp saved := by
    unfold ThumbReturn.stackMatch at hstack ⊢
    rwa [hmem _ (hstackSep 4 (by simp)).1, hmem _ (hstackSep 8 (by simp)).1,
      hmem _ (hstackSep 12 (by simp)).1, hmem _ (hstackSep 16 (by simp)).1,
      hmem _ (hstackSep 20 (by simp)).1]
  obtain ⟨hthumb, href⟩ := stop_returns m hrun hpc hop d.cpu sOff halt s.frame sp
    d.mem saved oldStatus hpool' hhalt (by rw [hmem _ hfwd, hstatus]) ha hs'
    (fun i hi => (hstackSep i hi).2) hreturn
  rw [hd]
  change ∃ ret, ((ThumbStop.stopHandler d.mem sOff d.cpu).bind fun t =>
    ThumbReturn.haltReturn t s.frame sp d.mem) = some ret ∧ _
  rw [hthumb]
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, href⟩
  · simp [ThumbReturn.writeWord]
  · change (ThumbReturn.writeWord d.mem (s.frame + 80) 0 (s.frame + 84)).map
      BitVec.toNat = some m.pc.val
    unfold ThumbReturn.writeWord
    erw [ite_eq_right (Ne.symm hfwd), hframe]
    exact congrArg some hpcMatch

/-- Byte dispatch through JUMPDEST reaches the selected continuation with
r7 matching the reference's new PC. The only memory change records the old PC
at frame+84. Fetch, table layout and installation of `evm_succ` are premises. -/
theorem byte_jumpdest_agrees (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 91#u8)
    (s : ThumbDispatch.DispatchState) (dOff jOff : BitVec 8)
    (table entry succSlot target oldPC : BitVec 32)
    (hmatch : s.bytePC.toNat = m.pc.val) (hnowrap : s.bytePC.toNat + 1 < 2^32)
    (hfetched : s.cpu.r0 = 91)
    (hslot : ThumbReturn.aligned (s.frame + 84)) (hwrite : s.mem (s.frame + 84) = some oldPC)
    (hdPool : s.mem (((s.cpu.pc + 6 + 4) &&& 0xfffffffc) + (dOff.zeroExtend 32 <<< 2)) = some table)
    (hdSep : ((s.cpu.pc + 6 + 4) &&& 0xfffffffc) + (dOff.zeroExtend 32 <<< 2) ≠ s.frame + 84)
    (hentry : s.mem (table + 364) = some entry) (htableSep : table + 364 ≠ s.frame + 84)
    (htableAlign : ThumbReturn.aligned (table + 364)) (hentryTag : entry.getLsbD 0 = true)
    (hjPool : s.mem ((((entry &&& 0xfffffffe) + 4) &&& 0xfffffffc) +
      (jOff.zeroExtend 32 <<< 2)) = some succSlot)
    (hjSep : (((entry &&& 0xfffffffe) + 4) &&& 0xfffffffc) +
      (jOff.zeroExtend 32 <<< 2) ≠ s.frame + 84)
    (hsucc : s.mem succSlot = some target) (hsuccSep : succSlot ≠ s.frame + 84)
    (hsuccAlign : ThumbReturn.aligned succSlot) (htag : target.getLsbD 0 = true) :
    ∃ t p,
      (ThumbDispatch.dispatchTail dOff s).bind (fun d => do
        let cpu ← ThumbStop.jumpdestHandler d.mem jOff d.cpu
        some {d with cpu := cpu}) = some t ∧
      t.cpu.pc = target &&& 0xfffffffe ∧ t.bytePC.toNat = p.val ∧
      t.mem (s.frame + 84) = some s.bytePC ∧
      (∀ addr, addr ≠ s.frame + 84 → t.mem addr = s.mem addr) ∧
      evm_ref.step m = ok (.Running, {m with pc := p}) := by
  have hcap := m.code.property
  obtain ⟨p, hadd, hp⟩ := pc_add m.pc 1#usize (by scalar_tac)
  have hindex : s.cpu.r0 <<< 2 = 364 := by rw [hfetched]; decide
  obtain ⟨d, hd, hdpc, hbyte, hframe, hmem⟩ :=
    ThumbDispatch.dispatchTail_correct s dOff table entry oldPC hslot hwrite hdPool hdSep
      (by rwa [hindex]) (by rwa [hindex]) (by rwa [hindex]) hentryTag
  have hjPool' : d.mem (((d.cpu.pc + 4) &&& 0xfffffffc) +
      (jOff.zeroExtend 32 <<< 2)) = some succSlot := by
    rw [hdpc]
    erw [hmem _ hjSep]
    exact hjPool
  have hj := ThumbStop.jumpdestHandler_correct d.cpu d.mem jOff succSlot target
    hjPool' hsuccAlign ((hmem _ hsuccSep).trans hsucc) htag
  rw [hd]
  change ∃ t p, (ThumbStop.jumpdestHandler d.mem jOff d.cpu).bind
    (fun cpu => some {d with cpu := cpu}) = some t ∧ _
  rw [hj]
  refine ⟨_, p, rfl, rfl, ?_, hframe, hmem, reference_jumpdest m hrun hpc hop p hadd⟩
  change d.bytePC.toNat = p.val
  rw [hbyte, BitVec.toNat_add]
  change (s.bytePC.toNat + 1) % 2^32 = p.val
  rw [Nat.mod_eq_of_lt hnowrap, hmatch]
  simpa using hp.symm

/-- A threaded JUMPDEST entry reaches `evm_succ` and leaves the bytecode PC
at the same value as the extracted step. Stream construction, the preceding
bounds check, and installation of the continuation are outside this theorem. -/
theorem threaded_jumpdest_agrees (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 91#u8)
    (s : ThumbDispatch.ThreadState) (bytePC entry succSlot target : BitVec 32)
    (off : BitVec 8) (hmatch : bytePC.toNat = m.pc.val)
    (hnowrap : bytePC.toNat + 1 < 2^32)
    (ha : ThumbReturn.aligned s.streamPC ∧ ThumbReturn.aligned (s.frame + 84))
    (hread : s.mem s.streamPC = some entry) (hentry : entry.getLsbD 0 = true)
    (hframe : s.mem (s.frame + 84) = some bytePC)
    (hpool : s.mem ((((entry &&& 0xfffffffe) + 4) &&& 0xfffffffc) +
      (off.zeroExtend 32 <<< 2)) = some succSlot)
    (hsep : (((entry &&& 0xfffffffe) + 4) &&& 0xfffffffc) +
      (off.zeroExtend 32 <<< 2) ≠ s.frame + 84)
    (hsucc : s.mem succSlot = some target) (hsuccSep : succSlot ≠ s.frame + 84)
    (hsuccAlign : ThumbReturn.aligned succSlot) (htag : target.getLsbD 0 = true) :
    ∃ t p,
      (ThumbDispatch.threadedTail bytePC s).bind (fun d => do
        let cpu ← ThumbStop.jumpdestHandler d.mem off d.cpu
        some { d with cpu := cpu }) = some t ∧
      t.cpu.pc = target &&& 0xfffffffe ∧ t.streamPC = s.streamPC + 4 ∧
      (t.mem (s.frame + 84)).map BitVec.toNat = some p.val ∧
      evm_ref.step m = ok (.Running, {m with pc := p}) := by
  have hcap := m.code.property
  obtain ⟨p, hadd, hp⟩ := pc_add m.pc 1#usize (by scalar_tac)
  obtain ⟨d, hd, hdpc, hstream, _, hwrite, hmem⟩ :=
    ThumbDispatch.threadedTail_correct s bytePC entry ha hread hframe hentry
  have hpool' : d.mem (((d.cpu.pc + 4) &&& 0xfffffffc) + (off.zeroExtend 32 <<< 2)) =
      some succSlot := by
    rw [hdpc]
    erw [hmem _ hsep]
    exact hpool
  have hsucc' : d.mem succSlot = some target := (hmem _ hsuccSep).trans hsucc
  have hj := ThumbStop.jumpdestHandler_correct d.cpu d.mem off succSlot target
    hpool' hsuccAlign hsucc' htag
  rw [hd]
  change ∃ t p, (ThumbStop.jumpdestHandler d.mem off d.cpu).bind
    (fun cpu => some {d with cpu := cpu}) = some t ∧ _
  rw [hj]
  refine ⟨_, p, rfl, rfl, hstream, ?_, reference_jumpdest m hrun hpc hop p hadd⟩
  change (d.mem (s.frame + 84)).map BitVec.toNat = some p.val
  rw [hwrite]
  simp only [Option.map_some, Option.some.injEq, BitVec.toNat_add]
  change (bytePC.toNat + 1) % 2^32 = p.val
  rw [Nat.mod_eq_of_lt hnowrap, hmatch]
  simpa using hp.symm

/-- The byte-loop bounds branch agrees with the extracted end-of-code step.
It skips dispatch and the status store is its only memory change. -/
theorem byte_eof_returns (m : Machine) (hrun : m.status = .Running)
    (cpu : ThumbStop.State) (frame sp bytePC len : ThumbReturn.Word)
    (mem : ThumbReturn.Memory) (saved : ThumbReturn.Saved) (old : ThumbReturn.Word)
    (hpc : bytePC.toNat = m.pc.val) (hlen : len.toNat = m.code.val.length)
    (hend : len.toNat ≤ bytePC.toNat)
    (hlenAlign : ThumbReturn.aligned (frame + 4)) (hlenRead : mem (frame + 4) = some len)
    (hwrite : mem (frame + 80) = some old)
    (ha : ThumbReturn.aligned (frame + 80) ∧ ThumbReturn.aligned sp)
    (hs : ThumbReturn.stackMatch mem sp saved)
    (hne : ∀ offset ∈ ([4, 8, 12, 16, 20] : List ThumbReturn.Word), sp + offset ≠ frame + 80)
    (htag : saved.lr.getLsbD 0 = true) :
    ThumbReturn.byteEofReturn cpu frame sp bytePC mem = some {
      status := 0
      pc := saved.lr &&& 0xfffffffe
      sp := sp + 24
      r4 := saved.r4
      r5 := saved.r5
      r6 := saved.r6
      r7 := saved.r7
      memory := ThumbReturn.writeWord mem (frame + 80) 0 } ∧
    evm_ref.step m = ok (.Stop, {m with status := .Stop}) := by
  refine ⟨?_, reference_eof m hrun (by simpa only [hlen, hpc] using hend)⟩
  rw [ThumbReturn.byteEofReturn_eq cpu frame sp bytePC len mem hlenAlign hlenRead hend]
  exact ThumbReturn.haltReturn_correct _ frame sp mem saved old hwrite ha hs hne htag

end PicoEvm.StopRefinement
