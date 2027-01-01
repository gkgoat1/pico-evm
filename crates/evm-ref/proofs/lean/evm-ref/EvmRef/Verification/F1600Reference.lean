import EvmRef.Verification.StopRefinement
import EvmSpec.Machine

/-! Reference semantics for the memory-aware KECCAKF1600 frame. The host's
permutation result is an explicit input; this module proves the extracted
layout, charging, and memory-write behavior around that input. -/

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open evm_ref
open PicoEvm.StopRefinement

namespace PicoEvm.F1600Reference

abbrev Range := core.ops.range.Range Usize
def rangeFrom (n : Usize) : Range := ⟨n, 200#usize⟩
abbrev next := core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
  core.Usize.Insts.CoreIterRangeStep

public theorem next_end : next (rangeFrom 200#usize) = ok (.none, rangeFrom 200#usize) := by
  simp [core.IteratorRange.next, rangeFrom, core.Usize.Insts.CoreCmpPartialOrdUsize,
    core.mkUPartialOrd]

public theorem next_lt (n : Usize) (hn : n.val < 200) :
    next (rangeFrom n) = ok (.some n, rangeFrom (n.wrapping_add 1#usize)) := by
  have hcmp : compare n.val 200 = .lt := Nat.compare_eq_lt.mpr hn
  have hpair : UScalar.overflowing_add n 1#usize = (n.wrapping_add 1#usize, false) := by
    have hov : ¬ n.val + (1#usize).val > UScalar.max .Usize := by scalar_tac
    have h := UScalar.overflowing_add_eq n 1#usize
    simp only [hov, ↓reduceIte] at h
    apply Prod.ext
    · apply UScalar.eq_of_val_eq
      rw [Usize.wrapping_add_val_eq]
      have hbound : n.val + (1#usize).val < UScalar.size .Usize := by
        rw [UScalar.size_UScalarTyUsize, Usize.size]
        have hm : Usize.max = 2^Usize.numBits - 1 := by rw [Usize.max]
        have hone : (1#usize).val = 1 := by decide
        rw [hone]
        have hmax : UScalar.max .Usize = Usize.max := UScalar.max_USize_eq
        rw [hmax] at hov
        have hpow : 200 < 2^Usize.numBits := by
          have hu : Usize.numBits = 32 ∨ Usize.numBits = 64 := by
            rw [Usize.numBits, UScalarTy.Usize_numBits_eq]
            exact System.Platform.numBits_eq
          rcases hu with hu | hu <;> simp [hu]
        omega
      rw [h.1]
      exact (Nat.mod_eq_of_lt hbound).symm
    · exact h.2
  simp [core.IteratorRange.next, rangeFrom, core.Usize.Insts.CoreCmpPartialOrdUsize,
    core.mkUPartialOrd, hcmp, core.Usize.Insts.CoreIterRangeStep.forward_checked,
    core.convert.TryFromUTInfallible.Blanket.try_from,
    core.convert.From.Blanket.from, core.num.Usize.checked_add,
    core.num.Usize.overflowing_add, rust_primitives.arithmetic.overflowing_add_usize,
    hpair, core.Usize.Insts.CoreCloneClone.clone]

public theorem next_val (n : Usize) (hn : n.val < 200) :
    (n.wrapping_add 1#usize).val = n.val + 1 := by
  rw [Usize.wrapping_add_val_eq]
  apply Nat.mod_eq_of_lt
  rw [UScalar.size_UScalarTyUsize, Usize.size]
  have hone : (1#usize).val = 1 := by decide
  rw [hone]
  have hpow : 200 < 2^Usize.numBits := by
    have hu : Usize.numBits = 32 ∨ Usize.numBits = 64 := by
      rw [Usize.numBits, UScalarTy.Usize_numBits_eq]
      exact System.Platform.numBits_eq
    rcases hu with hu | hu <;> simp [hu]
  omega

public theorem usize_checked_add_eq (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z, core.num.Usize.checked_add x y = ok (.some z) ∧ z.val = x.val + y.val := by
  have hn : ¬ x.val + y.val > UScalar.max .Usize := by
    rw [UScalar.max_USize_eq]
    omega
  have h := UScalar.overflowing_add_eq x y
  simp only [hn, ↓reduceIte] at h
  let z := (UScalar.overflowing_add x y).1
  have hpair : UScalar.overflowing_add x y = (z, false) := by
    apply Prod.ext
    · rfl
    · exact h.2
  refine ⟨z, ?_, h.1⟩
  simp [core.num.Usize.checked_add, core.num.Usize.overflowing_add,
    rust_primitives.arithmetic.overflowing_add_usize, hpair]

public theorem usize_checked_mul_eq (x y : Usize) (h : x.val * y.val ≤ Usize.max) :
    ∃ z, core.num.Usize.checked_mul x y = ok (.some z) ∧ z.val = x.val * y.val := by
  have hlt : x.val * y.val < 2^UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with hbits | hbits
    · rw [hbits]
      simp [Usize.max, Usize.numBits, hbits] at h
      norm_num
      omega
    · rw [hbits]
      simp [Usize.max, Usize.numBits, hbits] at h
      norm_num
      omega
  have hlt' : x.val * y.val < 2^System.Platform.numBits := by
    rwa [UScalarTy.Usize_numBits_eq] at hlt
  let z : Usize := (BitVec.ofNat UScalarTy.Usize.numBits (x.val * y.val))#uscalar
  have hzval : z.val = x.val * y.val := by
    change (BitVec.ofNat UScalarTy.Usize.numBits (x.val * y.val)).toNat = x.val * y.val
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlt
  refine ⟨z, ?_, hzval⟩
  simp [core.num.Usize.checked_mul, core.num.Usize.overflowing_mul,
    rust_primitives.arithmetic.overflowing_mul_usize, uoverflowing_mul, z, hlt']

public theorem u64_checked_mul_eq (x y : U64) (h : x.val * y.val ≤ U64.max) :
    ∃ z, core.num.U64.checked_mul x y = ok (.some z) ∧ z.val = x.val * y.val := by
  rw [U64.max_eq] at h
  have hlt : x.val * y.val < 2^UScalarTy.U64.numBits := by
    norm_num [UScalarTy.numBits]
    omega
  have hlt' : x.val * y.val < 18446744073709551616 := by
    norm_num [UScalarTy.numBits] at hlt
    exact hlt
  let z : U64 := (BitVec.ofNat UScalarTy.U64.numBits (x.val * y.val))#uscalar
  have hzval : z.val = x.val * y.val := by
    change (BitVec.ofNat UScalarTy.U64.numBits (x.val * y.val)).toNat = x.val * y.val
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlt
  refine ⟨z, ?_, hzval⟩
  simp [core.num.U64.checked_mul, core.num.U64.overflowing_mul,
    rust_primitives.arithmetic.overflowing_mul_u64, uoverflowing_mul, z, hlt']

public theorem u64_checked_add_eq (x y : U64) (h : x.val + y.val ≤ U64.max) :
    ∃ z, core.num.U64.checked_add x y = ok (.some z) ∧ z.val = x.val + y.val := by
  have hmax : UScalar.max .U64 = U64.max := by rw [UScalar.max_U64_eq, U64.max_eq]
  have hn : ¬ x.val + y.val > UScalar.max .U64 := by rw [hmax]; omega
  have h := UScalar.overflowing_add_eq x y
  simp only [hn, ↓reduceIte] at h
  let z := (UScalar.overflowing_add x y).1
  have hpair : UScalar.overflowing_add x y = (z, false) := by
    apply Prod.ext
    · rfl
    · exact h.2
  refine ⟨z, ?_, h.1⟩
  simp [core.num.U64.checked_add, core.num.U64.overflowing_add,
    rust_primitives.arithmetic.overflowing_add_u64, hpair]

public theorem u64_checked_sub_eq (x y : U64) (h : y.val ≤ x.val) :
    ∃ z, core.num.U64.checked_sub x y = ok (.some z) ∧ z.val = x.val - y.val := by
  let z : U64 := (x.bv - y.bv)#uscalar
  have hbv : y.bv ≤ x.bv := BitVec.le_def.mpr h
  have hzval : z.val = x.val - y.val := by
    change (x.bv - y.bv).toNat = x.val - y.val
    rw [BitVec.toNat_sub_of_le hbv, UScalar.bv_toNat, UScalar.bv_toNat]
  have hno : ¬ x.val < y.val := by omega
  refine ⟨z, ?_, hzval⟩
  simp [core.num.U64.checked_sub, core.num.U64.overflowing_sub,
    rust_primitives.arithmetic.overflowing_sub_u64, uoverflowing_sub, z, hno]

public theorem memory_cost_eq (words : U64) (hw : words.val ≤ 256) :
    ∃ cost, evm_ref.memory_cost words = ok (.some cost) ∧
      cost.val = 3 * words.val + words.val * words.val / 512 := by
  have hsquareBound : words.val * words.val ≤ U64.max := by
    have hmul := Nat.mul_le_mul hw hw
    rw [U64.max_eq]
    norm_num at hmul
    omega
  obtain ⟨square, hsquare, hsquarev⟩ := u64_checked_mul_eq words words hsquareBound
  obtain ⟨quadratic, hquadratic, hquadraticv, _⟩ :=
    UScalar.div_bv_spec square (y := 512#u64) (by decide)
  have hthreeBound : words.val * (3#u64 : U64).val ≤ U64.max := by
    have hthree : (3#u64 : U64).val = 3 := by decide
    rw [hthree]
    have hmul := Nat.mul_le_mul hw (by decide : 3 ≤ 3)
    rw [U64.max_eq]
    norm_num at hmul
    omega
  obtain ⟨three, hthree, hthreev⟩ := u64_checked_mul_eq words 3#u64 hthreeBound
  have haddBound : three.val + quadratic.val ≤ U64.max := by
    have hthreele : three.val ≤ 768 := by
      rw [hthreev]
      have hthree : (3#u64 : U64).val = 3 := by decide
      rw [hthree]
      have hmul := Nat.mul_le_mul hw (by decide : 3 ≤ 3)
      norm_num at hmul
      omega
    have hquadle : quadratic.val ≤ 65536 := by
      rw [hquadraticv, hsquarev]
      have h512 : (512#u64 : U64).val = 512 := by decide
      rw [h512]
      have hdiv := Nat.div_le_self (words.val * words.val) 512
      have hmul := Nat.mul_le_mul hw hw
      norm_num at hmul
      omega
    rw [U64.max_eq]
    omega
  obtain ⟨cost, hcost, hcostv⟩ := u64_checked_add_eq three quadratic haddBound
  refine ⟨cost, ?_, ?_⟩
  · simp [evm_ref.memory_cost, hsquare, hquadratic, hthree, hcost,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch]
  · have hthree' : (3#u64 : U64).val = 3 := by decide
    have h512 : (512#u64 : U64).val = 512 := by decide
    rw [hcostv, hthreev, hquadraticv, hsquarev, hthree', h512]
    omega

private theorem memoryCost_mono {a b : Nat} (h : a ≤ b) :
    3 * a + a * a / 512 ≤ 3 * b + b * b / 512 := by
  have hmul := Nat.mul_le_mul h h
  have hdiv : a * a / 512 ≤ b * b / 512 := Nat.div_le_div_right hmul
  omega

public theorem memory_expansion_cost_eq (current finish : Usize)
    (hcurrent : current.val ≤ 8192) (hend : finish.val ≤ 8192) :
    ∃ cost, evm_ref.memory_expansion_cost current finish = ok (.some cost) ∧
      cost.val = if finish.val ≤ current.val then 0
        else EvmSpec.memoryCost (finish.val / 32) -
          EvmSpec.memoryCost (current.val / 32) := by
  by_cases h : finish.val ≤ current.val
  · have hle : finish ≤ current := (UScalar.le_equiv _ _).mpr h
    refine ⟨0#u64, ?_, ?_⟩
    · simp [evm_ref.memory_expansion_cost, hle]
    · simp [h]
  · have hle : ¬ finish ≤ current := by
      intro hle
      have hval := (UScalar.le_equiv _ _).mp hle
      omega
    let current64 := UScalar.cast .U64 current
    let end64 := UScalar.cast .U64 finish
    have hcurrent64 : current64.val = current.val := by
      rw [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      norm_num [UScalarTy.numBits]
      omega
    have hend64 : end64.val = finish.val := by
      rw [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      norm_num [UScalarTy.numBits]
      omega
    obtain ⟨cw, hcw, hcwv, _⟩ :=
      UScalar.div_bv_spec current64 (y := 32#u64) (by decide)
    obtain ⟨ew, hew, hewv, _⟩ :=
      UScalar.div_bv_spec end64 (y := 32#u64) (by decide)
    have hcwval : cw.val = current.val / 32 := by
      have h32 : (32#u64 : U64).val = 32 := by decide
      rw [hcwv, hcurrent64, h32]
    have hewval : ew.val = finish.val / 32 := by
      have h32 : (32#u64 : U64).val = 32 := by decide
      rw [hewv, hend64, h32]
    obtain ⟨currentCost, hcurrentCost, hcurrentCostv⟩ :=
      memory_cost_eq cw (by rw [hcwval]; omega)
    obtain ⟨endCost, hendCost, hendCostv⟩ :=
      memory_cost_eq ew (by rw [hewval]; omega)
    have hwords : cw.val ≤ ew.val := by
      rw [hcwval, hewval]
      exact Nat.div_le_div_right (by omega)
    have hsubBound : currentCost.val ≤ endCost.val := by
      rw [hcurrentCostv, hendCostv]
      exact memoryCost_mono hwords
    obtain ⟨cost, hcost, hcostv⟩ := u64_checked_sub_eq endCost currentCost hsubBound
    refine ⟨cost, ?_, ?_⟩
    · simp [evm_ref.memory_expansion_cost, hle, Aeneas.Std.lift, current64, end64,
        hcw, hew, hcurrentCost, hendCost, hcost,
        core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch]
    · rw [hcostv, hendCostv, hcurrentCostv, hcwval, hewval, ite_eq_right h]
      simp [EvmSpec.memoryCost, EvmSpec.Gas.memory]

public theorem f1600_prepare_eq (offset current : Usize) (gas : U64)
    (hoffset : offset.val + 200 ≤ 8192) (hcurrent : current.val ≤ 8192) :
    ∃ (rounded : Usize) (cost : U64),
      rounded.val = EvmSpec.Memory.ceil32 (offset.val + 200) ∧
      cost.val = 60 + (EvmSpec.Memory.extend current.val [(offset.val, 200)]).1 ∧
      (gas.val < cost.val → evm_ref.f1600_prepare offset current gas = ok .none) ∧
      (cost.val ≤ gas.val → ∃ gas' : U64,
        evm_ref.f1600_prepare offset current gas = ok (.some (rounded, gas')) ∧
        gas'.val = gas.val - cost.val) := by
  have hmax : 8223 ≤ Usize.max := by scalar_tac
  have h200 : (200#usize : Usize).val = 200 := by decide
  have h31 : (31#usize : Usize).val = 31 := by decide
  have h32 : (32#usize : Usize).val = 32 := by decide
  obtain ⟨finish, hFinish, hFinishv⟩ :=
    usize_checked_add_eq offset 200#usize (by omega)
  rw [h200] at hFinishv
  obtain ⟨padded, hPadded, hPaddedv⟩ :=
    usize_checked_add_eq finish 31#usize (by omega)
  rw [h31] at hPaddedv
  obtain ⟨words, hWords, hWordsv, _⟩ :=
    UScalar.div_bv_spec padded (y := 32#usize) (by decide)
  rw [h32] at hWordsv
  rw [hPaddedv, hFinishv] at hWordsv
  have hwordBound : words.val * (32#usize : Usize).val ≤ Usize.max := by
    rw [h32, hWordsv]
    omega
  obtain ⟨rounded, hRounded, hRoundedv⟩ :=
    usize_checked_mul_eq words 32#usize hwordBound
  rw [h32, hWordsv] at hRoundedv
  have hroundedValue : rounded.val = EvmSpec.Memory.ceil32 (offset.val + 200) := by
    rw [hRoundedv]
    simp [EvmSpec.Memory.ceil32, EvmSpec.ceilWords]
  have hroundedLe : rounded.val ≤ 8192 := by rw [hRoundedv]; omega
  obtain ⟨expansion, hexpansion, hexpansionv⟩ :=
    memory_expansion_cost_eq current rounded hcurrent hroundedLe
  have hexpandModel : expansion.val =
      (EvmSpec.Memory.extend current.val [(offset.val, 200)]).1 := by
    rw [hexpansionv, hroundedValue]
    simp [EvmSpec.Memory.extend]
    split <;> simp
  have hwordsLe : rounded.val / 32 ≤ 256 := by rw [hRoundedv]; omega
  have hmono : EvmSpec.memoryCost (rounded.val / 32) ≤ EvmSpec.memoryCost 256 := by
    simpa [EvmSpec.memoryCost, EvmSpec.Gas.memory] using (memoryCost_mono hwordsLe)
  have htop : EvmSpec.memoryCost 256 ≤ 896 := by
    norm_num [EvmSpec.memoryCost, EvmSpec.Gas.memory]
  have hexpansionLe : expansion.val ≤ 896 := by
    rw [hexpansionv]
    split
    · omega
    · have hsub := Nat.sub_le (EvmSpec.memoryCost (rounded.val / 32))
        (EvmSpec.memoryCost (current.val / 32))
      omega
  have hcostBound : (60#u64 : U64).val + expansion.val ≤ U64.max := by
    have h60 : (60#u64 : U64).val = 60 := by decide
    rw [h60, U64.max_eq]
    omega
  obtain ⟨cost, hCost, hCostv⟩ := u64_checked_add_eq 60#u64 expansion hcostBound
  have h60 : (60#u64 : U64).val = 60 := by decide
  rw [h60] at hCostv
  have hcostModel : cost.val =
      60 + (EvmSpec.Memory.extend current.val [(offset.val, 200)]).1 := by
    rw [hCostv, hexpandModel]
  refine Exists.intro rounded ?_
  refine Exists.intro cost ?_
  refine And.intro hroundedValue ?_
  refine And.intro hcostModel ?_
  constructor
  · intro hgas
    have hgas' : gas < cost := (UScalar.lt_equiv _ _).mpr hgas
    simp only [evm_ref.f1600_prepare, hFinish, hPadded, hWords, hRounded, hexpansion,
      hCost, Aeneas.Std.bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch]
    rw [ite_eq_left hgas']
  · intro hgas
    have hgasne : ¬ gas < cost := by
      intro hlt
      have hval := (UScalar.lt_equiv _ _).mp hlt
      omega
    obtain ⟨gas', hGas', hGas'v⟩ := u64_checked_sub_eq gas cost (by omega)
    refine Exists.intro gas' ?_
    constructor
    · simp only [evm_ref.f1600_prepare, hFinish, hPadded, hWords, hRounded, hexpansion,
        hCost, Aeneas.Std.bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch]
      rw [ite_eq_right hgasne, hGas']
      simp only [Aeneas.Std.bind_ok]
    · exact hGas'v

/-- The list-level write performed from byte `n` through byte 199. -/
def writeFrom (offset : Nat) (permuted : List U8) (n : Nat) (mem : List U8) : List U8 :=
  if n < 200 then
    writeFrom offset permuted (n + 1) (mem.set (offset + n) (permuted.getD n 0#u8))
  else mem
termination_by 200 - n

/-- The extracted range loop agrees with `writeFrom`. -/
public theorem write_loop (permuted : Array U8 200#usize) (offset n : Usize)
    (hn : n.val ≤ 200) (v : alloc.vec.Vec U8)
    (hoffset : offset.val + 200 ≤ Usize.max)
    (hv : offset.val + 200 ≤ v.val.length) :
    ∃ result, evm_ref.step_f1600_loop (rangeFrom n) v permuted offset = ok result ∧
      result.val = writeFrom offset.val permuted.val n.val v.val := by
  unfold evm_ref.step_f1600_loop
  rw [Aeneas.Std.loop.eq_1]
  by_cases hn0 : n.val = 200
  · have hn' : n = 200#usize := by scalar_tac
    subst n
    refine ⟨v, ?_, ?_⟩
    · simp [evm_ref.step_f1600_loop.body, next_end]
    · simp [writeFrom]
  · have hlt : n.val < 200 := by omega
    let n1 := n.wrapping_add 1#usize
    have hn1 : n1.val = n.val + 1 := next_val n hlt
    have hnext : next (rangeFrom n) = ok (.some n, rangeFrom n1) := next_lt n hlt
    have hp : n.val < permuted.val.length := by simpa using hlt
    have hread : permuted.index_usize n = ok permuted.val[n.val] := by
      simp [Aeneas.Std.Array.index_usize, List.getElem?_eq_getElem hp]
    obtain ⟨index, hindex, hindexv⟩ := pc_add offset n (by omega)
    have hindexlt : index.val < v.val.length := by omega
    obtain ⟨back, hback, hbackval⟩ := vec_index_mut_ok v index hindexlt
    let byte := permuted.val[n.val]
    let v1 := back byte
    have hv1 : v1.val = v.val.set index.val byte := hbackval byte
    have hbody : evm_ref.step_f1600_loop.body permuted offset (rangeFrom n) v =
        ok (ControlFlow.cont (rangeFrom n1, v1)) := by
      simp [evm_ref.step_f1600_loop.body, hnext, hread, hindex, hback, byte, v1]
    obtain ⟨r, hr, hval⟩ := write_loop permuted offset n1 (by omega) v1
      (by omega) (by rw [hv1]; simpa using hv)
    refine ⟨r, ?_, ?_⟩
    · simpa [hbody, evm_ref.step_f1600_loop] using hr
    · rw [hval, hn1, hv1, hindexv]
      have hget : permuted.val.getD n.val 0#u8 = byte := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
        simp [byte]
      conv_rhs => rw [writeFrom]
      rw [ite_eq_left hlt, hget]
termination_by 200 - n.val
decreasing_by
  show 200 - n1.val < 200 - n.val
  omega

/-- Fold form of `writeFrom`, with indices starting at `n`. -/
def writeFold (offset : Nat) (permuted : List U8) (n : Nat) (mem : List U8) : List U8 :=
  (List.range' n (200 - n)).foldl
    (fun d i => d.set (offset + i) (permuted.getD i 0#u8)) mem

public theorem writeFrom_eq_fold (offset : Nat) (permuted : List U8) (n : Nat)
    (hn : n ≤ 200) (mem : List U8) :
    writeFrom offset permuted n mem = writeFold offset permuted n mem := by
  rw [writeFrom]
  by_cases h : n < 200
  · rw [ite_eq_left h]
    have hlen : 200 - n = (200 - (n + 1)) + 1 := by omega
    rw [writeFold, hlen, List.range'_succ, List.foldl_cons]
    exact writeFrom_eq_fold offset permuted (n + 1) (by omega) _
  · rw [ite_eq_right h]
    have hn200 : n = 200 := by omega
    subst n
    simp [writeFold]
termination_by 200 - n
decreasing_by
  show 200 - (n + 1) < 200 - n
  omega

public theorem writeFrom_zero (offset : Nat) (permuted : List U8) (mem : List U8) :
    writeFrom offset permuted 0 mem =
      (List.range 200).foldl
        (fun d i => d.set (offset + i) (permuted.getD i 0#u8)) mem := by
  rw [writeFrom_eq_fold offset permuted 0 (by omega) mem]
  simp only [writeFold, Nat.sub_zero]
  rw [← List.range_eq_range']

private theorem clone_bytes (l : List U8) :
    l.mapM core.U8.Insts.CoreCloneClone.clone = ok l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [List.mapM_cons, core.U8.Insts.CoreCloneClone.clone, ih]
    rw [← pure_tc_eq xs, map_pure, pure_tc_eq]

/-- Growing a byte vector with `resize` appends the expected zero suffix. -/
public theorem resize_zero_growth (v : alloc.vec.Vec U8) (n : Usize)
    (h : v.val.length < n.val) :
    ∃ v', alloc.vec.Vec.resize core.U8.Insts.CoreCloneClone v n 0#u8 = ok v' ∧
      v'.val = v.val.resize n.val 0#u8 := by
  have hlen : (Slice.len v).val = v.val.length := Slice.len_val v
  obtain ⟨i, hi, hiv⟩ := uscalar_sub_val n (Slice.len v) (by omega)
  rw [hlen] at hiv
  have himax : i.val ≤ Usize.max := by
    have hn : n.val ≤ Usize.max := by scalar_tac
    omega
  let extra : alloc.vec.Vec U8 := Slice.from (List.replicate i.val 0#u8) (by simpa using himax)
  have hcreate : rust_primitives.sequence.seq_create core.U8.Insts.CoreCloneClone 0#u8 i =
      ok extra := by
    by_cases hz : i.val = 0
    · simp only [rust_primitives.sequence.seq_create, hz, ite_true]
      apply congrArg (fun x : Slice U8 => ok x)
      apply Slice.ext
      simp [extra, hz]
    · have hlt : i.val - 1 < Usize.max := by omega
      have hs : i.val - 1 + 1 = i.val := by omega
      simp [rust_primitives.sequence.seq_create, hz, hlt, clone_bytes, RustM.match.ok, extra]
      apply congrArg (fun x : Slice U8 => ok x)
      apply Slice.ext
      simp only [Slice.from_val, ← List.replicate_succ', hs]
  have hcombined : (v.val ++ List.replicate i.val 0#u8).length ≤ Usize.max := by
    have hn : n.val ≤ Usize.max := by scalar_tac
    simp only [List.length_append, List.length_replicate]
    omega
  let result : alloc.vec.Vec U8 := Slice.from (v.val ++ List.replicate i.val 0#u8) hcombined
  have hconcat : rust_primitives.sequence.seq_concat v extra =
      ok (result, Slice.new U8) := by
    simp only [rust_primitives.sequence.seq_concat, extra, Slice.from_val]
    rw [dite_eq_left hcombined]
    rfl
  refine ⟨result, ?_, ?_⟩
  · simp [alloc.vec.Vec.resize, rust_primitives.sequence.seq_len, ite_eq_left h, hi,
      hcreate, hconcat, Aeneas.Std.bind_ok]
    refine (Aeneas.Std.bind_ok _ _).trans ?_
    rfl
  · rw [Slice.from_val]
    simp [List.resize, List.take_of_length_le (Nat.le_of_lt h), ← hiv]

/-- Successful F1600 execution after the host supplies `permuted`. -/
public theorem step_f1600_success (m : MemoryMachine) (permuted : Array U8 200#usize)
    (word : Array U8 32#usize) (m1 : Machine) (offset : Usize)
    (hrun : m.machine.status = .Running)
    (hpc : m.machine.pc.val < m.machine.code.val.length)
    (hop : m.machine.code.val[m.machine.pc.val] = 33#u8)
    (hpop : evm_ref.pop m.machine = ok (.Ok word, m1))
    (hdest : evm_ref.dest_index word = ok (.Some offset))
    (hoffset : offset.val + 200 ≤ 8192) (hcurrent : m.memory.val.length ≤ 8192)
    (hgas : 60 + (EvmSpec.Memory.extend m.memory.val.length [(offset.val, 200)]).1 ≤ m.gas.val)
    (hpcNext : m1.pc.val + 1 ≤ Usize.max) :
    ∃ (rounded : Usize) (cost gas' : U64) (v v1 : alloc.vec.Vec U8) (pc : Usize),
      rounded.val = EvmSpec.Memory.ceil32 (offset.val + 200) ∧
      cost.val = 60 + (EvmSpec.Memory.extend m.memory.val.length [(offset.val, 200)]).1 ∧
      v.val = (if rounded.val > m.memory.val.length then
        m.memory.val.resize rounded.val 0#u8 else m.memory.val) ∧
      v1.val = writeFrom offset.val permuted.val 0 v.val ∧
      pc.val = m1.pc.val + 1 ∧ gas'.val = m.gas.val - cost.val ∧
      evm_ref.step_f1600 m permuted = ok (.Running,
        { machine := { m1 with pc := pc, status := .Running }, memory := v1, gas := gas' }) := by
  have hmax : 8223 ≤ Usize.max := by scalar_tac
  obtain ⟨current, hcurrentLen, hcurrentVal⟩ := vec_len_ok m.memory
  have hcurrentEq : Slice.len m.memory = current := by
    apply UScalar.eq_of_val_eq
    exact (Slice.len_val m.memory).trans hcurrentVal.symm
  rw [← hcurrentVal] at hcurrent
  obtain ⟨rounded, cost, hroundedValue, hcostModel, _, hsuccess⟩ :=
    f1600_prepare_eq offset current m.gas hoffset hcurrent
  rw [hcurrentVal] at hcostModel
  have hgasCost : cost.val ≤ m.gas.val := by rwa [hcostModel]
  obtain ⟨gas', hprepare, hgas'v⟩ := hsuccess hgasCost
  have hceil : offset.val + 200 ≤ rounded.val := by
    rw [hroundedValue]
    simp [EvmSpec.Memory.ceil32, EvmSpec.ceilWords]
    omega
  obtain ⟨v, hv, hvval⟩ : ∃ v : alloc.vec.Vec U8,
      (if rounded > current then
        alloc.vec.Vec.resize core.U8.Insts.CoreCloneClone m.memory rounded 0#u8
      else ok m.memory) = ok v ∧
      v.val = (if rounded.val > m.memory.val.length then
        m.memory.val.resize rounded.val 0#u8 else m.memory.val) := by
    by_cases hgrow : rounded.val > m.memory.val.length
    · have hgrow' : rounded > current := (UScalar.lt_equiv _ _).mpr (by rwa [hcurrentVal])
      obtain ⟨v, hv, hvval⟩ := resize_zero_growth m.memory rounded (by
        simpa [hcurrentVal] using hgrow)
      refine ⟨v, ?_, ?_⟩
      · rw [ite_eq_left hgrow']
        exact hv
      · rw [ite_eq_left hgrow]
        exact hvval
    · have hgrow' : ¬ rounded > current := by
        intro hlt
        have hval := (UScalar.lt_equiv _ _).mp hlt
        rw [hcurrentVal] at hval
        omega
      refine ⟨m.memory, ?_, ?_⟩
      · rw [ite_eq_right hgrow']
      · rw [ite_eq_right hgrow]
  have hvbound : offset.val + 200 ≤ v.val.length := by
    rw [hvval]
    by_cases hgrow : rounded.val > m.memory.val.length
    · rw [ite_eq_left hgrow, List.resize_length]
      exact hceil
    · rw [ite_eq_right hgrow]
      omega
  obtain ⟨v1, hv1, hv1val⟩ := write_loop permuted offset 0#usize (by decide) v
    (by omega) hvbound
  have hv1' : evm_ref.step_f1600_loop
      { start := 0#usize, «end» := 200#usize } v permuted offset = ok v1 := hv1
  obtain ⟨pc, hpcAdd, hpcVal⟩ := usize_checked_add_eq m1.pc 1#usize hpcNext
  have hcode := vec_index_ok m.machine.code m.machine.pc hpc
  refine ⟨rounded, cost, gas', v, v1, pc, hroundedValue, hcostModel, hvval, hv1val,
    hpcVal, hgas'v, ?_⟩
  simp [evm_ref.step_f1600, hrun, core.cmp.PartialEq.ne.default,
    Status.Insts.CoreCmpPartialEqStatus.eq, alloc.vec.Vec.len,
    rust_primitives.sequence.seq_len, UScalar.le_equiv, Nat.not_le.mpr hpc,
    hcode, hop, hpop, hdest, hcurrentEq, hprepare, hpcAdd]
  by_cases hgrow : current.val < rounded.val
  · have hgrow' : rounded > current := (UScalar.lt_equiv _ _).mpr hgrow
    have hv'' : alloc.vec.Vec.resize core.U8.Insts.CoreCloneClone m.memory rounded 0#u8 =
        ok v := by
      rw [ite_eq_left hgrow'] at hv
      exact hv
    rw [ite_eq_left hgrow, hv'']
    simp only [Aeneas.Std.bind_ok]
    rw [hv1']
    simp only [Aeneas.Std.bind_ok]
  · have hgrow' : ¬ rounded > current := by
      intro hlt
      have hval := (UScalar.lt_equiv _ _).mp hlt
      exact hgrow hval
    have hv'' : ok m.memory = ok v := by
      rw [ite_eq_right hgrow'] at hv
      exact hv
    rw [ite_eq_right hgrow, hv'']
    simp only [Aeneas.Std.bind_ok]
    rw [hv1']
    simp only [Aeneas.Std.bind_ok]

end PicoEvm.F1600Reference
