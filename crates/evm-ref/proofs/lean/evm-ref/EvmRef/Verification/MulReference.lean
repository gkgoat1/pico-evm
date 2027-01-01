module

public import EvmRef.Verification.ThumbMul

@[expose] public section

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM

namespace PicoEvm.MulReference

private theorem checked {ty : UScalarTy} (n : Nat) (h : UScalar.inBounds ty n) :
    ∃ z : UScalar ty, UScalar.tryMk ty n = ok z ∧ z.val = n := by
  have hs := UScalar.tryMkOpt_eq ty n
  cases he : UScalar.tryMkOpt ty n with
  | none => rw [he] at hs; exact (hs h).elim
  | some z =>
    rw [he] at hs
    exact ⟨z, by simp [UScalar.tryMk, he, ofOption], hs.1⟩

private theorem add {ty : UScalarTy} (x y : UScalar ty) (h : x.val + y.val < 2^ty.numBits) :
    ∃ z : UScalar ty, x + y = ok z ∧ z.val = x.val + y.val := by
  have hs := UScalar.add_equiv x y
  cases hm : (x + y : RustM (UScalar ty)).match with
  | ok z =>
    rw [hm] at hs
    exact ⟨z, RustM.match.isOk.mp hm, hs.2.1⟩
  | vis e k => cases e; simp_all
  | div => simp_all

/-- The arithmetic fragment of the extracted inner body, after the loads. -/
def digit (acc a b : U8) (carry : U32) : RustM (U8 × U32) := do
  let p ← UScalar.cast .U32 a * UScalar.cast .U32 b
  let s ← UScalar.cast .U32 acc + p
  let t ← s + carry
  let c ← t >>> 8#i32
  ok (UScalar.cast .U8 t, c)

/-- All checked arithmetic succeeds. The new byte and carry represent the
exact accumulated partial product, and the carry bound is inductive. -/
theorem digit_correct (acc a b : U8) (carry : U32) (hc : carry.val ≤ 255) :
    ∃ d c, digit acc a b carry = ok (d, c) ∧
      d.val + 256 * c.val = acc.val + a.val * b.val + carry.val ∧ c.val ≤ 255 := by
  let x := UScalar.cast .U32 a
  let y := UScalar.cast .U32 b
  let v := UScalar.cast .U32 acc
  have ha : a.val < 256 := a.bv.isLt
  have hb : b.val < 256 := b.bv.isLt
  have hv : acc.val < 256 := acc.bv.isLt
  have cast_byte (u : U8) : (UScalar.cast .U32 u).val = u.val := by
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    change u.val < 2^32
    have hu : u.val < 256 := u.bv.isLt
    omega
  have hx : x.val = a.val := cast_byte a
  have hy : y.val = b.val := cast_byte b
  have hv' : v.val = acc.val := cast_byte acc
  have hmul := Nat.mul_le_mul (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hb)
  obtain ⟨p, hp, hpv⟩ := checked (ty := .U32) (x.val * y.val) (by rw [hx, hy]; change _ < 2^32; omega)
  have hm : (x * y : RustM U32) = ok p := hp
  obtain ⟨s, hs, hsv⟩ := add v p (by rw [hv', hpv, hx, hy]; change _ < 2^32; omega)
  obtain ⟨t, ht, htv⟩ := add s carry (by rw [hsv, hv', hpv, hx, hy]; change _ < 2^32; omega)
  have hval : t.val = acc.val + a.val * b.val + carry.val := by rw [htv, hsv, hv', hpv, hx, hy]
  let c : U32 := ⟨t.bv >>> 8⟩
  have hshr : (t >>> 8#i32 : RustM U32) = ok c := by
    change UScalar.shiftRight_IScalar t 8#i32 = _
    simp [UScalar.shiftRight_IScalar, UScalar.shiftRight, c]
  have hcv : c.val = t.val / 256 := by
    change (t.bv >>> 8).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  refine ⟨UScalar.cast .U8 t, c, ?_, ?_⟩
  · change Aeneas.Std.bind (x * y) (fun p =>
      Aeneas.Std.bind (v + p) (fun s =>
      Aeneas.Std.bind (s + carry) (fun t =>
      Aeneas.Std.bind (t >>> 8#i32) (fun c => ok (UScalar.cast .U8 t, c))))) = _
    erw [hm, bind_ok, hs, bind_ok, ht, bind_ok, hshr, bind_ok]
  · rw [UScalar.cast_val_eq, hcv]
    change t.val % 256 + 256 * (t.val / 256) = _ ∧ t.val / 256 ≤ 255
    omega

abbrev Acc := Aeneas.Std.Array U8 64#usize
open AddReference (WordBytes ReverseRange reverseTo next next_zero next_sub next_val)

private theorem small_usize (n : Nat) (hn : n ≤ 64) : n < 2^UScalarTy.Usize.numBits := by
  change n < 2 ^ System.Platform.numBits
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega

/-- One extracted inner-loop iteration agrees with the checked digit contract. -/
theorem inner_body (a b : WordBytes) (i n : Usize) (acc : Acc) (carry : U32)
    (hi : i.val < 32) (hn : 0 < n.val) (hn' : n.val ≤ 32) (hc : carry.val ≤ 255) :
    ∃ (k : Usize) (d : U8) (c : U32), k.val = i.val + n.val ∧ c.val ≤ 255 ∧
      (∀ (hk : k.val < acc.val.length), d.val + 256 * c.val =
        acc.val[k.val].val + (a.val[i.val]'(by simpa using hi)).val *
          (b.val[(n.wrapping_sub 1#usize).val]'(by
            have h := next_val n hn
            rw [h]
            have hb : b.val.length = 32 := b.property
            rw [hb]
            omega)).val + carry.val) ∧
      evm_ref.wrapping_mul_loop0_loop0.body a b i (reverseTo n) acc carry =
        ok (.cont (reverseTo (n.wrapping_sub 1#usize), acc.set k d, c)) := by
  let j := n.wrapping_sub 1#usize
  have hj : j.val + 1 = n.val := by
    dsimp [j]
    have h := next_val n hn
    omega
  obtain ⟨ij, hij, hijv⟩ := add i j (small_usize _ (by omega))
  obtain ⟨k, hk, hkv⟩ := add ij 1#usize
      (small_usize _ (by change ij.val + 1 ≤ 64; omega))
  have hkv' : k.val = i.val + n.val := by change k.val = ij.val + 1 at hkv; omega
  have hjU : j.val < 32 := by
    dsimp [j]
    have h := next_val n hn
    omega
  have ha : i.val < a.val.length := by simpa using hi
  have hb : j.val < b.val.length := by
    simpa [WordBytes] using hjU
  have hacc : k.val < acc.val.length := by
    have haLen : acc.val.length = 64 := by simp
    rw [haLen]
    rw [hkv']
    omega
  obtain ⟨d, c, he, hv, hcarry⟩ := digit_correct acc.val[k.val] a.val[i.val] b.val[j.val] carry hc
  have hupdate (x : U8) : acc.update k x = ok (acc.set k x) := by
    simp [Aeneas.Std.Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem hacc]
  have readAt {N : Usize} (xs : Aeneas.Std.Array U8 N) (idx : Usize)
      (h : idx.val < xs.val.length) : xs.index_usize idx = ok xs.val[idx.val] := by
    simp [Aeneas.Std.Array.index_usize, List.getElem?_eq_getElem h]
  refine ⟨k, d, c, hkv', hcarry, fun _ => hv, ?_⟩
  have hnext : next (reverseTo n) = ok (some j, reverseTo j) := next_sub n hn
  unfold evm_ref.wrapping_mul_loop0_loop0.body
  simp only [hnext, bind_ok]
  change (do
    let ij' ← i + j
    let k' ← ij' + 1#usize
    let v ← acc.index_usize k'
    let v' ← lift (UScalar.cast .U32 v)
    let x ← a.index_usize i
    let x' ← lift (UScalar.cast .U32 x)
    let y ← b.index_usize j
    let y' ← lift (UScalar.cast .U32 y)
    let p ← x' * y'
    let s ← v' + p
    let t ← s + carry
    let d' ← lift (UScalar.cast .U8 t)
    let out ← acc.update k' d'
    let c' ← t >>> 8#i32
    ok (ControlFlow.cont (reverseTo j, out, c') :
      ControlFlow (ReverseRange × Acc × U32) (Acc × U32))) = _
  simp only [hij, readAt a i ha, readAt b j hb, lift, Bind.bind]
  simp only [hk, readAt acc k hacc, bind_ok, hupdate]
  let finish (p : U8 × U32) : RustM (ControlFlow (ReverseRange × Acc × U32) (Acc × U32)) :=
    ok (.cont (reverseTo j, acc.set k p.1, p.2))
  have h := congrArg (fun m => Aeneas.Std.bind m finish) he
  simpa only [digit, bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok, finish] using h

/-- The extracted inner loop is total under the byte-sized bounds: every row
iteration succeeds, preserves the 64-byte accumulator shape, and returns a
carry bounded by one byte. This is the composition boundary for the later
word-value theorem. -/
theorem inner_loop_total (a b : WordBytes) (i n : Usize) (acc : Acc) (carry : U32)
    (hi : i.val < 32) (hn : n.val ≤ 32) (hc : carry.val ≤ 255) :
    ∃ out finalCarry,
      evm_ref.wrapping_mul_loop0_loop0 (reverseTo n) a b acc i carry =
        ok (out, finalCarry) ∧ finalCarry.val ≤ 255 := by
  unfold evm_ref.wrapping_mul_loop0_loop0
  rw [Aeneas.Std.loop.eq_1]
  by_cases hn0 : n.val = 0
  · have hn' : n = 0#usize := UScalar.eq_of_val_eq hn0
    subst n
    refine ⟨acc, carry, ?_, hc⟩
    simp [evm_ref.wrapping_mul_loop0_loop0.body, next_zero]
  · let j := n.wrapping_sub 1#usize
    have hj : j.val + 1 = n.val := by
      dsimp [j]
      have h := next_val n (by omega)
      omega
    have hjlt : j.val < n.val := by omega
    obtain ⟨k, d, c, hk, hcarry, hd, hbody⟩ :=
      inner_body a b i n acc carry hi (by omega) hn hc
    obtain ⟨out, finalCarry, hloop, hfinal⟩ :=
      inner_loop_total a b i j (acc.set k d) c hi (by omega) hcarry
    refine ⟨out, finalCarry, ?_, hfinal⟩
    have hnext : next (reverseTo n) = ok (.Some j, reverseTo j) :=
      next_sub n (by omega)
    have hbody' : evm_ref.wrapping_mul_loop0_loop0.body a b i
        (reverseTo n) acc carry =
        ok (.cont (reverseTo j, acc.set k d, c)) := hbody
    simpa [hnext, hbody', evm_ref.wrapping_mul_loop0_loop0] using hloop
termination_by n.val
decreasing_by
  change j.val < n.val
  omega

/-- The checked arithmetic used by carry propagation always has a result byte
and a bounded next carry. -/
theorem carry_arithmetic (byte : U8) (carry : U32) (hc : carry.val ≤ 255) :
    ∃ prod next, (UScalar.cast .U32 byte + carry = ok prod) ∧
      (prod >>> 8#i32 = ok next) ∧ next.val ≤ 1 ∧
      (UScalar.cast .U8 prod).val + 256 * next.val = byte.val + carry.val := by
  have hb : byte.val < 256 := byte.bv.isLt
  have hcast : (UScalar.cast .U32 byte).val = byte.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by
      have hpow : 256 < 2^UScalarTy.U32.numBits := by decide
      omega)
  have hsum : (UScalar.cast .U32 byte).val + carry.val < 2^32 := by
    rw [hcast]
    omega
  obtain ⟨prod, hp, hpv⟩ := add (UScalar.cast .U32 byte) carry hsum
  let next : U32 := ⟨prod.bv >>> 8⟩
  have hs : prod >>> 8#i32 = ok next := by
    change UScalar.shiftRight_IScalar prod 8#i32 = _
    simp [UScalar.shiftRight_IScalar, UScalar.shiftRight, next]
  have hnext : next.val = prod.val / 256 := by
    change (prod.bv >>> 8).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  rw [hcast] at hpv
  refine ⟨prod, next, hp, hs, ?_, ?_⟩
  · rw [hnext, hpv]; omega
  · rw [UScalar.cast_val_eq, hnext]
    change prod.val % 256 + 256 * (prod.val / 256) = byte.val + carry.val
    omega

private theorem checked_prev (k : Usize) (hk : 0 < k.val) :
    k - 1#usize = ok (k.wrapping_sub 1#usize) := by
  have hlt : k.val - 1 < 2^UScalarTy.Usize.numBits :=
    lt_of_le_of_lt (Nat.sub_le ..) k.bv.isLt
  have he : (⟨BitVec.ofNat _ (k.val - 1)⟩ : Usize) = k.wrapping_sub 1#usize := by
    apply UScalar.eq_of_val_eq
    rw [next_val k hk]
    change (BitVec.ofNat _ (k.val - 1)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  change UScalar.sub k 1#usize = _
  have hle : ¬ k.val < (1#usize).val := by change ¬ k.val < 1; omega
  simp only [UScalar.sub, ite_eq_right hle]
  exact congrArg ok he

/-- Zero carry stops before any byte access. -/
theorem carry_body_zero (acc : Acc) (k : Usize) :
    evm_ref.wrapping_mul_loop0_loop1.body acc 0#u32 k = ok (.done acc) := by
  simp [evm_ref.wrapping_mul_loop0_loop1.body]

/-- A positive carry writes the low byte once, then either drops overflow
past the first byte or continues at the preceding index. -/
theorem carry_body (acc : Acc) (carry : U32) (k : Usize)
    (hk : k.val < acc.val.length) (hp : 0 < carry.val) (hc : carry.val ≤ 255) :
    ∃ d : U8, ∃ c : U32, c.val ≤ 1 ∧
      d.val + 256 * c.val = acc.val[k.val].val + carry.val ∧
      evm_ref.wrapping_mul_loop0_loop1.body acc carry k = ok
        (if k = 0#usize then .done (acc.set k d)
         else .cont (acc.set k d, c, k.wrapping_sub 1#usize)) := by
  obtain ⟨prod, c, hadd, hshift, hc', hd⟩ := carry_arithmetic acc.val[k.val] carry hc
  have hread : acc.index_usize k = ok acc.val[k.val] := by
    simp [Aeneas.Std.Array.index_usize, List.getElem?_eq_getElem hk]
  have hmut : acc.index_mut_usize k = ok (acc.val[k.val], acc.set k) := by
    simp [Aeneas.Std.Array.index_mut_usize, hread]
  have hcond : carry > 0#u32 := hp
  refine ⟨UScalar.cast .U8 prod, c, hc', hd, ?_⟩
  simp only [evm_ref.wrapping_mul_loop0_loop1.body, hcond, ite_true, hread, bind_ok,
    hadd, hmut, hshift, lift]
  by_cases hz : k = 0#usize
  · simp [hz]
  · have hkpos : 0 < k.val := by
      exact Nat.pos_of_ne_zero (fun he => hz (UScalar.eq_of_val_eq he))
    simp [hz, checked_prev k hkpos]

/-- Decode the Rust accumulator. Its list is big-endian, unlike the Thumb
helper's scratch buffer. -/
def accValue (acc : Acc) : Nat := ThumbAdd.value (acc.val.map U8.bv).reverse

private theorem value_set (xs : List (BitVec 8)) (k : Nat) (d : BitVec 8)
    (hk : k < xs.length) :
    ThumbAdd.value (xs.set k d).reverse + 256 ^ (xs.length - 1 - k) * xs[k].toNat =
      ThumbAdd.value xs.reverse + 256 ^ (xs.length - 1 - k) * d.toNat := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => simp [ThumbMul.value_append, ThumbAdd.value]; omega
    | succ k =>
      have h : k < xs.length := by simp at hk; omega
      have hexp : xs.length - (k + 1) = xs.length - 1 - k := by omega
      simpa [ThumbMul.value_append, ThumbAdd.value, hexp, Nat.add_assoc, Nat.add_left_comm] using
        congrArg (fun v : Nat => 256 ^ xs.length * x.toNat + v) (ih k h)

private theorem accValue_set (acc : Acc) (k : Usize) (d : U8) (hk : k.val < acc.val.length) :
    accValue (acc.set k d) + 256 ^ (63 - k.val) * acc.val[k.val].val =
      accValue acc + 256 ^ (63 - k.val) * d.val := by
  have hmap : k.val < (acc.val.map U8.bv).length := by simpa using hk
  simpa [accValue, Aeneas.Std.Array.set_val_eq, List.map_set] using
    value_set (acc.val.map U8.bv) k.val d.bv hmap

/-- The extracted carry loop adds the incoming carry at the specified byte,
modulo the full accumulator width, and never fails. -/
theorem carry_loop (acc : Acc) (carry : U32) (k : Usize)
    (hk : k.val < 64) (hc : carry.val ≤ 255) :
    ∃ out, evm_ref.wrapping_mul_loop0_loop1 acc carry k = ok out ∧
      Nat.ModEq (256 ^ 64) (accValue out) (accValue acc + 256 ^ (63 - k.val) * carry.val) := by
  by_cases hcz : carry.val = 0
  · have he : carry = 0#u32 := UScalar.eq_of_val_eq hcz
    subst carry
    refine ⟨acc, ?_, ?_⟩
    · unfold evm_ref.wrapping_mul_loop0_loop1
      rw [Aeneas.Std.loop.eq_1]
      simp [carry_body_zero]
    · simpa only [hcz, Nat.mul_zero, Nat.add_zero] using Nat.ModEq.refl (accValue acc)
  · have hr : k.val < acc.val.length := by simpa using hk
    obtain ⟨d, c, hc', hd, hbody⟩ := carry_body acc carry k hr (Nat.pos_of_ne_zero hcz) hc
    let w := 256 ^ (63 - k.val)
    have hset : accValue (acc.set k d) + w * (256 * c.val) = accValue acc + w * carry.val := by
      have hs := accValue_set acc k d hr
      have he := congrArg (fun v : Nat => w * v) hd
      simp only [Nat.mul_add] at he
      change accValue (acc.set k d) + w * acc.val[k.val].val = accValue acc + w * d.val at hs
      omega
    by_cases hz : k = 0#usize
    · refine ⟨acc.set k d, ?_, ?_⟩
      · unfold evm_ref.wrapping_mul_loop0_loop1
        rw [Aeneas.Std.loop.eq_1]
        have hd' := hbody
        rw [ite_eq_left hz] at hd'
        simp only [hd', bind_ok]
      · rw [← hset]
        have he : 63 - k.val = 63 := by rw [hz]; rfl
        have hw : w * (256 * c.val) = 256 ^ 64 * c.val := by
          dsimp only [w]
          rw [he, ← Nat.mul_assoc, ← pow_succ]
        rw [hw]
        change accValue (acc.set k d) % 256 ^ 64 = _
        rw [Nat.add_comm, Nat.mul_add_mod_self_left]
    · let j := k.wrapping_sub 1#usize
      have hkpos : 0 < k.val := Nat.pos_of_ne_zero (fun he => hz (UScalar.eq_of_val_eq he))
      have hj : j.val = k.val - 1 := next_val k hkpos
      obtain ⟨out, hout, hv⟩ := carry_loop (acc.set k d) c j (by omega) (by omega)
      refine ⟨out, ?_, ?_⟩
      · unfold evm_ref.wrapping_mul_loop0_loop1
        rw [Aeneas.Std.loop.eq_1]
        simpa [hbody, hz, evm_ref.wrapping_mul_loop0_loop1] using hout
      · have he : 63 - j.val = (63 - k.val) + 1 := by omega
        rw [he, pow_succ (256 : Nat) (63 - k.val), Nat.mul_assoc] at hv
        change Nat.ModEq (256 ^ 64) (accValue out) (accValue (acc.set k d) + w * (256 * c.val)) at hv
        rwa [hset] at hv
termination_by k.val
decreasing_by
  change j.val < k.val
  omega

/-- The numeric value of the unprocessed big-endian prefix. -/
def prefixValue (b : WordBytes) (n : Nat) : Nat :=
  ThumbAdd.value ((AddReference.bytes b).take n).reverse

private theorem prefix_succ (b : WordBytes) (j : Nat) (hj : j < b.val.length) :
    prefixValue b (j + 1) = b.val[j].val + 256 * prefixValue b j := by
  have h : j < (AddReference.bytes b).length := by simpa [AddReference.bytes] using hj
  unfold prefixValue
  rw [List.take_succ_eq_append_getElem h]
  simp [AddReference.bytes, ThumbAdd.value]

/-- The inner product row preserves the exact weighted sum of the accumulator
and the carry, whose final destination is at big-endian index `i`. -/
theorem inner_loop_value (a b : WordBytes) (i n : Usize) (acc : Acc) (carry : U32)
    (hi : i.val < 32) (hn : n.val ≤ 32) (hc : carry.val ≤ 255) :
    ∃ out finalCarry,
      evm_ref.wrapping_mul_loop0_loop0 (reverseTo n) a b acc i carry = ok (out, finalCarry) ∧
      finalCarry.val ≤ 255 ∧
      accValue out + 256 ^ (63 - i.val) * finalCarry.val =
        accValue acc + 256 ^ (63 - i.val - n.val) *
          ((a.val[i.val]'(by simpa using hi)).val * prefixValue b n.val + carry.val) := by
  by_cases hz : n.val = 0
  · have he : n = 0#usize := UScalar.eq_of_val_eq hz
    subst n
    refine ⟨acc, carry, ?_, hc, ?_⟩
    · unfold evm_ref.wrapping_mul_loop0_loop0
      rw [Aeneas.Std.loop.eq_1]
      simp [evm_ref.wrapping_mul_loop0_loop0.body, next_zero]
    · simp [prefixValue, ThumbAdd.value]
  · have hnpos : 0 < n.val := Nat.pos_of_ne_zero hz
    let j := n.wrapping_sub 1#usize
    have hjv : j.val = n.val - 1 := next_val n hnpos
    have hjs : j.val + 1 = n.val := by omega
    obtain ⟨k, d, c, hk, hcarry, hd, hbody⟩ := inner_body a b i n acc carry hi hnpos hn hc
    have hbound : k.val < acc.val.length := by
      have hlen : acc.val.length = 64 := acc.property
      omega
    have hb : j.val < b.val.length := by
      have hlen : b.val.length = 32 := b.property
      omega
    have ha : i.val < a.val.length := by simpa using hi
    have hd' : d.val + 256 * c.val = acc.val[k.val].val + a.val[i.val].val * b.val[j.val].val + carry.val :=
      hd hbound
    obtain ⟨out, finalCarry, hloop, hfinal, hval⟩ :=
      inner_loop_value a b i j (acc.set k d) c hi (by omega) hcarry
    refine ⟨out, finalCarry, ?_, hfinal, ?_⟩
    · unfold evm_ref.wrapping_mul_loop0_loop0
      rw [Aeneas.Std.loop.eq_1]
      simpa [hbody, evm_ref.wrapping_mul_loop0_loop0] using hloop
    · let w : Nat := 256 ^ (63 - k.val)
      have hweight : 63 - i.val - j.val = (63 - k.val) + 1 := by omega
      have he : 63 - i.val - n.val = 63 - k.val := by omega
      have hp : prefixValue b n.val = b.val[j.val].val + 256 * prefixValue b j.val := by
        rw [← hjs, prefix_succ b j.val hb]
      rw [hval, hweight, pow_succ, he, hp]
      have hset : accValue (acc.set k d) + w * acc.val[k.val].val = accValue acc + w * d.val :=
        accValue_set acc k d hbound
      have hscaled : w * (d.val + 256 * c.val) =
          w * (acc.val[k.val].val + a.val[i.val].val * b.val[j.val].val + carry.val) :=
        congrArg (fun x : Nat => w * x) hd'
      change accValue (acc.set k d) + w * 256 * (a.val[i.val].val * prefixValue b j.val + c.val) =
        accValue acc + w * (a.val[i.val].val * (b.val[j.val].val + 256 * prefixValue b j.val) + carry.val)
      simp only [Nat.mul_add] at hscaled ⊢
      rw [← Nat.mul_assoc w 256 c.val] at hscaled
      have hcommon : (w * 256) * (a.val[i.val].val * prefixValue b j.val) =
          w * (a.val[i.val].val * (256 * prefixValue b j.val)) := by ac_rfl
      rw [hcommon]
      omega
termination_by n.val
decreasing_by
  change j.val < n.val
  omega

private theorem outer_body_next (a b : WordBytes) (n accIndex : Usize) (acc mid out : Acc) (c : U32)
    (hn : 0 < n.val) (hi : accIndex = n.wrapping_sub 1#usize)
    (hinner : evm_ref.wrapping_mul_loop0_loop0 (reverseTo 32#usize) a b acc accIndex 0#u32 =
      ok (mid, c))
    (hcarry : evm_ref.wrapping_mul_loop0_loop1 mid c accIndex = ok out) :
    evm_ref.wrapping_mul_loop0.body (reverseTo 32#usize) a b (reverseTo n) acc =
      ok (.cont (reverseTo accIndex, out)) := by
  have hnext : next (reverseTo n) = ok (.Some accIndex, reverseTo accIndex) := hi ▸ next_sub n hn
  simp [evm_ref.wrapping_mul_loop0.body, hnext, hinner, hcarry]

/-- The outer loop adds the product of the remaining left-operand prefix and
 the right operand at the corresponding alignment, modulo the full buffer. -/
theorem outer_loop_value (a b : WordBytes) (n : Usize) (acc : Acc) (hn : n.val ≤ 32) :
    ∃ out, evm_ref.wrapping_mul_loop0 (reverseTo 32#usize) (reverseTo n) a b acc = ok out ∧
      Nat.ModEq (256 ^ 64) (accValue out)
        (accValue acc + 256 ^ (32 - n.val) * prefixValue a n.val * prefixValue b 32) := by
  by_cases hz : n.val = 0
  · have hzero : n = 0#usize := UScalar.eq_of_val_eq hz
    subst n
    refine ⟨acc, ?_, ?_⟩
    · unfold evm_ref.wrapping_mul_loop0
      rw [Aeneas.Std.loop.eq_1]
      simp [evm_ref.wrapping_mul_loop0.body, next_zero]
    · simpa only [hz, prefixValue, List.take_zero, List.reverse_nil, ThumbAdd.value,
        Nat.mul_zero, Nat.zero_mul, Nat.add_zero] using Nat.ModEq.refl (accValue acc)
  · have hnpos : 0 < n.val := Nat.pos_of_ne_zero hz
    let i := n.wrapping_sub 1#usize
    have hiv : i.val = n.val - 1 := next_val n hnpos
    have his : i.val + 1 = n.val := by omega
    have hi : i.val < 32 := by omega
    have ha : i.val < a.val.length := by simpa using hi
    obtain ⟨mid, c, hinner, hc, hrow⟩ :=
      inner_loop_value a b i 32#usize acc 0#u32 hi (by simp) (by simp)
    obtain ⟨after, hcarry, hvalue⟩ := carry_loop mid c i (by omega) hc
    obtain ⟨out, hrest, htotal⟩ := outer_loop_value a b i after (by omega)
    refine ⟨out, ?_, ?_⟩
    · have hbody := outer_body_next a b n i acc mid after c hnpos rfl hinner hcarry
      unfold evm_ref.wrapping_mul_loop0
      rw [Aeneas.Std.loop.eq_1]
      simpa only [hbody, bind_ok, evm_ref.wrapping_mul_loop0] using hrest
    · have hrow' : accValue mid + 256 ^ (63 - i.val) * c.val =
          accValue acc + 256 ^ (32 - n.val) * a.val[i.val].val * prefixValue b 32 := by
        have he : 63 - i.val - 32 = 32 - n.val := by omega
        change _ = accValue acc + 256 ^ (63 - i.val - 32) *
          (a.val[i.val].val * prefixValue b 32 + 0) at hrow
        rwa [he, Nat.add_zero, ← Nat.mul_assoc] at hrow
      rw [hrow'] at hvalue
      have hp : prefixValue a n.val = a.val[i.val].val + 256 * prefixValue a i.val := by
        rw [← his, prefix_succ a i.val ha]
      refine (htotal.trans (hvalue.add (Nat.ModEq.refl _))).trans ?_
      have hpow : 32 - i.val = (32 - n.val) + 1 := by omega
      rw [hp, hpow, pow_succ (256 : Nat) (32 - n.val)]
      ring_nf
      exact Nat.ModEq.refl _
termination_by n.val
decreasing_by
  change i.val < n.val
  omega

/-- The low 32 bytes, in big-endian order. -/
def lowBytes (acc : Acc) : List (BitVec 8) := (acc.val.drop 32).map U8.bv

theorem lowBytes_value (acc : Acc) :
    ThumbAdd.value (lowBytes acc).reverse = accValue acc % 256 ^ 32 := by
  have hlen : (acc.val.map U8.bv).length = 64 := by simp
  unfold lowBytes accValue
  rw [List.map_drop, List.reverse_drop, hlen]
  exact ThumbMul.value_take _ 32 (by simp [hlen])

private theorem clone_bytes (l : List U8) :
    l.mapM core.U8.Insts.CoreCloneClone.clone = ok l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [List.mapM_cons, core.U8.Insts.CoreCloneClone.clone, ih]
    rw [← pure_tc_eq xs, map_pure, pure_tc_eq]

private abbrev RepeatInst (len : Usize) :=
  core.array.repeat.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT len core.U8.Insts.CoreCloneClone

private theorem repeat_go (len : Usize) (b : U8) (s : Slice U8) (n k : Nat)
    (hs : s.val = List.replicate (n + k) b) :
    ∃ rest : Slice U8, rest.val = List.replicate k b ∧
      rust_primitives.slice.array_from_fn_go (RepeatInst len) s n = ok (List.replicate n b, rest) := by
  induction n generalizing k with
  | zero => exact ⟨s, by simpa only [Nat.zero_add] using hs, rfl⟩
  | succ n ih =>
    obtain ⟨tail, htail, hgo⟩ := ih (k + 1) (by rw [hs, show n + 1 + k = n + (k + 1) by omega])
    have hk : k ≤ Usize.max := by
      have hf := tail.property
      rw [htail, List.length_replicate] at hf
      omega
    let rest := Slice.from (List.replicate k b) (by simpa using hk)
    have hpop (i : Usize) : (RepeatInst len).call_mut tail i = ok (b, rest) := by
      simp [core.array.repeat.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT.call_mut,
        rust_primitives.sequence.seq_remove, htail, List.replicate_succ, rest]
      rfl
    refine ⟨rest, Slice.from_val _ _, ?_⟩
    simp only [rust_primitives.slice.array_from_fn_go, hgo]
    refine (bind_ok _ _).trans ?_
    change (do
      let q ← (RepeatInst len).call_mut tail ⟨BitVec.ofNat _ n⟩
      ok (List.replicate n b ++ [q.1], q.2)) = _
    rw [hpop]
    refine (bind_ok _ _).trans ?_
    rw [List.replicate_succ']
    rfl

public theorem repeat_byte (len : Usize) (b : U8) :
    core.array.repeat len core.U8.Insts.CoreCloneClone b =
      ok (Aeneas.Std.Array.repeat len b) := by
  have hsize : len.val ≤ Usize.max := by scalar_tac
  let s := Slice.from (List.replicate len.val b) (by simpa using hsize)
  have hcreate : rust_primitives.sequence.seq_create core.U8.Insts.CoreCloneClone b len = ok s := by
    by_cases hz : len.val = 0
    · simp only [rust_primitives.sequence.seq_create, hz, ite_true]
      apply congrArg (fun x : Slice U8 => ok x)
      apply Slice.ext
      simp [s, hz]
    · have hlt : len.val - 1 < Usize.max := by omega
      have hs : len.val - 1 + 1 = len.val := by omega
      simp [rust_primitives.sequence.seq_create, hz, hlt, clone_bytes, RustM.match.ok, s]
      apply congrArg (fun x : Slice U8 => ok x)
      apply Slice.ext
      simp only [Slice.from_val, ← List.replicate_succ', hs]
  obtain ⟨rest, _, hgo⟩ := repeat_go len b s len.val 0 (Slice.from_val _ _)
  rw [core.array.repeat, hcreate]
  refine (bind_ok _ _).trans ?_
  unfold rust_primitives.slice.array_from_fn
  rw [hgo]
  refine (bind_ok _ _).trans ?_
  simp [Aeneas.Std.Array.repeat]

public theorem repeat_zero (len : Usize) :
    core.array.repeat len core.U8.Insts.CoreCloneClone 0#u8 =
      ok (Aeneas.Std.Array.repeat len 0#u8) :=
  repeat_byte len 0#u8

private abbrev lowSliceIndex :=
  core.Slice.Insts.CoreOpsIndexIndex
    (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8)

private def lowSlice (acc : Acc) : Slice U8 :=
  Slice.from (acc.val.drop 32) (by
    have h : 32 ≤ Usize.max := by scalar_tac
    simpa using h)

private theorem lowSlice_read (acc : Acc) :
    core.Array.Insts.CoreOpsIndexIndex.index lowSliceIndex acc
      { start := 32#usize, «end» := 64#usize } = ok (lowSlice acc) := by
  have ht : (acc.val.drop 32).take 32 = acc.val.drop 32 := List.take_of_length_le (by simp)
  simp [core.Array.Insts.CoreOpsIndexIndex.index, core.array.Array.as_slice,
    rust_primitives.slice.array_as_slice, core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice, Slice.subslice,
    UScalar.le_equiv, lowSlice, List.slice, ht]

private theorem lowSlice_copy (out : WordBytes) (acc : Acc) :
    core.slice.Slice.copy_from_slice core.U8.Insts.CoreMarkerCopy out.to_slice (lowSlice acc) =
      ok (lowSlice acc) := by
  have h : (lowSlice acc).val.length = 32 := by simp [lowSlice]
  simp [core.slice.Slice.copy_from_slice, rust_primitives.slice.slice_clone_from_slice, h]
  have he := congrArg RustM.match (clone_bytes (lowSlice acc).val)
  simp only [RustM.match.ok] at he
  split
  · rename_i cloned hcase
    have hv : cloned = (lowSlice acc).val := by
      rw [hcase] at he
      cases he
      rfl
    apply congrArg (fun x : Slice U8 => ok x)
    exact Slice.ext _ _ ((Slice.from_val _ _).trans hv)
  · rename_i hcase
    rw [hcase] at he
    cases he
  · rename_i hcase
    rw [hcase] at he
    cases he

/-- The extracted wrapper zeroes the buffer and returns bytes 32 through 63
of the computed big-endian accumulator. -/
theorem wrapping_mul_slice (a b : WordBytes) :
    ∃ out acc, evm_ref.wrapping_mul a b = ok out ∧ out.val = acc.val.drop 32 ∧
      Nat.ModEq (256 ^ 64) (accValue acc) (prefixValue a 32 * prefixValue b 32) := by
  let zero : Acc := Aeneas.Std.Array.repeat 64#usize 0#u8
  obtain ⟨acc, hloop, hv⟩ := outer_loop_value a b 32#usize zero (by simp)
  have hz : accValue zero = 0 := by
    have h (n : Nat) : ThumbAdd.value (List.replicate n 0) = 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ, ThumbAdd.value, ih]
        rfl
    simpa [accValue, zero] using h 64
  let out := Aeneas.Std.Array.from_slice (Aeneas.Std.Array.repeat 32#usize 0#u8) (lowSlice acc)
  have hlen : (lowSlice acc).val.length = (32#usize).val := by simp [lowSlice]
  refine ⟨out, acc, ?_, ?_, ?_⟩
  · unfold evm_ref.wrapping_mul
    have he := hloop
    dsimp only [reverseTo, zero] at he
    simp [repeat_zero, core.iter.traits.iterator.Iterator.rev.default,
      core.iter.adapters.rev.Rev.new, he,
      core.array.Array.as_mut_slice, rust_primitives.slice.array_as_mut_slice,
      Aeneas.Std.Array.to_slice_mut, lowSlice_read, lowSlice_copy, out]
  · simpa only [out, lowSlice, Slice.from_val] using
      Aeneas.Std.Array.from_slice_val (Aeneas.Std.Array.repeat 32#usize 0#u8) (lowSlice acc) hlen
  · simpa [hz] using hv

private theorem prefix_full (a : WordBytes) :
    prefixValue a 32 = ThumbAdd.value (AddReference.bytes a).reverse := by
  unfold prefixValue
  rw [List.take_of_length_le (by simp [AddReference.bytes])]

/-- The complete extracted Rust multiplication returns the EVM word product. -/
theorem wrapping_mul_word (a b : WordBytes) :
    ∃ out, evm_ref.wrapping_mul a b = ok out ∧
      AddReference.decode out = AddReference.decode a * AddReference.decode b := by
  obtain ⟨out, acc, hr, hbytes, hv⟩ := wrapping_mul_slice a b
  have hl : AddReference.bytes out = lowBytes acc := congrArg (List.map U8.bv) hbytes
  have hmod := hv.of_dvd (Nat.pow_dvd_pow 256 (show 32 ≤ 64 by decide))
  change accValue acc % 256 ^ 32 = (prefixValue a 32 * prefixValue b 32) % 256 ^ 32 at hmod
  refine ⟨out, hr, BitVec.eq_of_toNat_eq ?_⟩
  simp only [AddReference.decode, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.fromBEBytes,
    BitVec.toNat_cast, AddReference.fromLEBytes_value]
  rw [hl, lowBytes_value, hmod, prefix_full, prefix_full]
  change ((ThumbAdd.value (AddReference.bytes a).reverse *
      ThumbAdd.value (AddReference.bytes b).reverse) % 2^256) % 2^256 = _
  rw [Nat.mod_mod, Nat.mul_mod]

/-- Rust and the projected Thumb wrapper give the same decoded result. -/
theorem wrapping_mul_thumb (a b : WordBytes) :
    ∃ out, evm_ref.wrapping_mul a b = ok out ∧
      AddReference.decode out =
        (BitVec.fromBEBytes (ThumbMul.lowProductBE (AddReference.bytes a) (AddReference.bytes b))).setWidth 256 := by
  obtain ⟨out, hr, hw⟩ := wrapping_mul_word a b
  exact ⟨out, hr, hw.trans (ThumbMul.lowProductBE_correct _ _
    (by simp [AddReference.bytes]) (by simp [AddReference.bytes])).symm⟩

end PicoEvm.MulReference
