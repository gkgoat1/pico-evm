module

public import EvmRef.Assumptions.EvmModel
public import EvmRef.Extraction
public import EvmRef.Verification.ThumbDispatch
public import EvmRef.Verification.MulReference
public import EvmRef.Verification.ThumbSub
public import EvmRef.Verification.XorReference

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
the extracted reference's direct array index. -/
theorem decode_byte_value (a : AddReference.WordBytes) (i : Nat) (hi : i < 32) :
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

private theorem two_pop_underflow (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length)
    (hop : (((m.code.val[m.pc.val] = 1#u8 ∨ m.code.val[m.pc.val] = 87#u8) ∨
      m.code.val[m.pc.val] = 2#u8) ∨ m.code.val[m.pc.val] = 3#u8) ∨
      (m.code.val[m.pc.val] = 24#u8 ∨ m.code.val[m.pc.val] = 26#u8))
    (hs : m.stack.val.length < 2) :
    ∃ stk : alloc.vec.Vec AddReference.WordBytes, stk.val = [] ∧
      evm_ref.step m = ok (.Underflow, {m with stack := stk, status := .Underflow}) := by
  cases he : m.stack.val with
  | nil =>
    refine ⟨m.stack, he, ?_⟩
    have hp := pop_empty m he
    rcases hop with (((hop | hop) | hop) | hop) | hop | hop <;>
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
    rcases hop with (((hop | hop) | hop) | hop) | hop | hop <;>
      (simp [evm_ref.step, hrun, core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq,
        alloc.vec.Vec.len, rust_primitives.sequence.seq_len, UScalar.le_equiv,
        Nat.not_le.mpr hpc, code_index _ _ hpc, hop, hp, hp₂]; rfl)

/-- ADD and JUMPI leave an empty stack and the original PC on underflow. -/
theorem reference_two_pop_underflow (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length)
    (hop : m.code.val[m.pc.val] = 1#u8 ∨ m.code.val[m.pc.val] = 87#u8)
    (hs : m.stack.val.length < 2) :
    ∃ stk : alloc.vec.Vec AddReference.WordBytes, stk.val = [] ∧
      evm_ref.step m = ok (.Underflow, {m with stack := stk, status := .Underflow}) :=
  two_pop_underflow m hrun hpc (.inl (.inl (.inl hop))) hs

/-- MUL underflow leaves the reference PC unchanged and consumes a lone operand. -/
theorem reference_mul_underflow (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 2#u8)
    (hs : m.stack.val.length < 2) :
    ∃ stk : alloc.vec.Vec AddReference.WordBytes, stk.val = [] ∧
      evm_ref.step m = ok (.Underflow, {m with stack := stk, status := .Underflow}) :=
  two_pop_underflow m hrun hpc (.inl (.inl (.inr hop))) hs

/-- SUB underflow leaves the reference PC unchanged and consumes a lone operand. -/
theorem reference_sub_underflow (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 3#u8)
    (hs : m.stack.val.length < 2) :
    ∃ stk : alloc.vec.Vec AddReference.WordBytes, stk.val = [] ∧
      evm_ref.step m = ok (.Underflow, {m with stack := stk, status := .Underflow}) :=
  two_pop_underflow m hrun hpc (.inl (.inr hop)) hs

/-- XOR underflow leaves the reference PC unchanged and consumes a lone operand. -/
theorem reference_xor_underflow (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 24#u8)
    (hs : m.stack.val.length < 2) :
    ∃ stk : alloc.vec.Vec AddReference.WordBytes, stk.val = [] ∧
      evm_ref.step m = ok (.Underflow, {m with stack := stk, status := .Underflow}) :=
  two_pop_underflow m hrun hpc (.inr (.inl hop)) hs

/-- BYTE underflow leaves the reference PC unchanged and consumes a lone operand. -/
theorem reference_byte_underflow (m : Machine) (hrun : m.status = .Running)
    (hpc : m.pc.val < m.code.val.length) (hop : m.code.val[m.pc.val] = 26#u8)
    (hs : m.stack.val.length < 2) :
    ∃ stk : alloc.vec.Vec AddReference.WordBytes, stk.val = [] ∧
      evm_ref.step m = ok (.Underflow, {m with stack := stk, status := .Underflow}) :=
  two_pop_underflow m hrun hpc (.inr (.inr hop)) hs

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
