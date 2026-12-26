import MpcRef.Verification.Rv32Xor

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open mpc_ref

namespace MpcRef.Rv32Xor

private theorem usize_bits : 2^32 ≤ 2^UScalarTy.Usize.numBits := by
  change 2^32 ≤ 2^System.Platform.numBits
  rcases System.Platform.numBits_eq with h | h
  · rw [h]
  · rw [h]
    decide

private theorem cast_pc (pc : U32) : (UScalar.cast .Usize pc).val = pc.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le pc.bv.isLt usize_bits)

private def codeEnd (program : Slice U32) : Usize :=
  usaturating_mul (Slice.len program) 4#usize

private theorem codeEnd_val (program : Slice U32) (h : program.val.length ≤ 10000) :
    (codeEnd program).val = 4 * program.val.length := by
  have hm : program.val.length * 4 < 2^UScalarTy.Usize.numBits := by
    have hf := usize_bits
    omega
  have hb : program.val.length * 4 ≤ UScalar.max .Usize := by
    rw [UScalar.max]
    omega
  have h4 : (4#usize).val = 4 := by scalar_tac
  unfold codeEnd usaturating_mul
  change (BitVec.ofNat _ (min (UScalar.max .Usize) ((Slice.len program).val * (4#usize).val))).toNat = _
  rw [Slice.len_val, h4, min_eq_right hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]
  omega

private theorem steps_succ (steps : Usize) (h : steps.val < 10000) :
    ∃ k : Usize, steps + 1#usize = ok k ∧ k.val = steps.val + 1 := by
  have hspec := Usize.add_bv_spec (x := steps) (y := 1#usize) (by
    rw [Usize.max]
    have h1 : (1#usize).val = 1 := by scalar_tac
    have hb : 2^32 ≤ 2^Usize.numBits := by rw [Usize.numBits]; exact usize_bits
    rw [h1]
    omega)
  have heq := UScalar.add_equiv steps 1#usize
  cases hm : (steps + 1#usize : RustM Usize).match with
  | ok k =>
    rw [hm] at heq
    exact ⟨k, RustM.match.isOk.mp hm, heq.2.1⟩
  | vis e k =>
    rw [RustM.match.isVis.mp hm] at hspec
    simp at hspec
  | div =>
    rw [hm] at heq
    contradiction

/-- EOF is checked before alignment or instruction fetch. -/
theorem run_body_eof (program : Slice U32) (g : rv32.RvGuest) (ts : Slice Triple) (steps : Usize)
    (hcap : program.val.length ≤ 10000) (hp : 4 * program.val.length ≤ g.pc.val) :
    rv32.RvGuest.run_loop.body program g ts steps = ok (ControlFlow.done (.Ok (), g, ts)) := by
  have hend : (usaturating_mul (Slice.len program) 4#usize).val = 4 * program.val.length :=
    codeEnd_val program hcap
  have h : ¬ g.pc.val < 4 * program.val.length := Nat.not_lt_of_ge hp
  simp [rv32.RvGuest.run_loop.body, core.slice.Slice.len, rust_primitives.slice.slice_length,
    core.num.Usize.saturating_mul, rust_primitives.arithmetic.saturating_mul_usize, lift,
    UScalar.lt_equiv, hend, h]

/-- At an aligned in-bounds PC within the budget, a successful step on the
indexed word is exactly the loop body's continuation. -/
theorem run_body_fetch (program : Slice U32) (g next : rv32.RvGuest) (ts rest : Slice Triple)
    (steps : Usize) (i : Nat) (inst : U32)
    (hcap : program.val.length ≤ 10000) (hp : g.pc.val = 4 * i) (hs : steps.val < 10000)
    (hi : program.val[i]? = some inst)
    (hstep : rv32.RvGuest.step g inst ts = ok (.Ok (), next, rest)) :
    ∃ k : Usize, k.val = steps.val + 1 ∧
      rv32.RvGuest.run_loop.body program g ts steps = ok (ControlFlow.cont (next, rest, k)) := by
  have hb := (List.getElem?_eq_some_iff.mp hi).1
  have hend : (usaturating_mul (Slice.len program) 4#usize).val = 4 * program.val.length :=
    codeEnd_val program hcap
  have h : g.pc.val < 4 * program.val.length := by omega
  have ha : g.pc &&& 3#u32 = 0#u32 := by
    apply UScalar.eq_of_val_eq
    change (g.pc.bv &&& 3).toNat = 0
    rw [BitVec.toNat_and]
    change g.pc.val &&& 3 = 0
    rw [Nat.and_two_pow_sub_one_eq_mod g.pc.val 2, hp]
    omega
  obtain ⟨q, hdiv, hq⟩ := UScalar.div_spec g.pc (y := 4#u32) (by decide)
  have hqi : (UScalar.cast .Usize q).val = i := by
    rw [cast_pc, hq, hp]
    change 4 * i / 4 = i
    omega
  have hread : Slice.index_usize program (UScalar.cast .Usize q) = ok inst := by
    simp [Slice.index_usize, hqi, hi]
  obtain ⟨k, hk, hkv⟩ := steps_succ steps hs
  refine ⟨k, hkv, ?_⟩
  simp [rv32.RvGuest.run_loop.body, core.slice.Slice.len, rust_primitives.slice.slice_length,
    core.num.Usize.saturating_mul, rust_primitives.arithmetic.saturating_mul_usize, lift,
    UScalar.lt_equiv, hend, h, hs, ha, hdiv, hread, hstep,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, hk]

/-- Successful linear execution of supplied words, threading the triple slice. -/
inductive LinearTrace : rv32.RvGuest → Slice Triple → List U32 → rv32.RvGuest → Slice Triple → Prop
  | nil (g : rv32.RvGuest) (ts : Slice Triple) : LinearTrace g ts [] g ts
  | cons {g next after : rv32.RvGuest} {ts rest final : Slice Triple} {inst : U32} {tail : List U32}
      (step : rv32.RvGuest.step g inst ts = ok (.Ok (), next, rest))
      (pc : next.pc = g.pc.wrapping_add 4#u32)
      (more : LinearTrace next rest tail after final) : LinearTrace g ts (inst :: tail) after final

theorem LinearTrace.supplied {g after : rv32.RvGuest} {ts rest : Slice Triple}
    {words : List U32} (trace : LinearTrace g ts words after rest) :
    runSupplied g ts words = ok (.Ok (), after, rest) := by
  induction trace with
  | nil => rfl
  | cons step _ _ ih => rw [runSupplied, step, bind_ok]; exact ih

theorem LinearTrace.pc_eq {g after : rv32.RvGuest} {ts rest : Slice Triple}
    {words : List U32} (trace : LinearTrace g ts words after rest) :
    after.pc = advancePC g.pc words.length := by
  induction trace with
  | nil => rfl
  | cons _ pc _ ih => rw [ih, pc]; rfl

/-- The extracted loop follows a successful linear trace, passing the returned slice to the next step. -/
theorem LinearTrace.fetched (program : Slice U32) (steps : Usize) (i : Nat)
    (hcap : program.val.length ≤ 10000) {g after : rv32.RvGuest} {ts rest : Slice Triple}
    {words : List U32} (trace : LinearTrace g ts words after rest)
    (hw : program.val.drop i = words) (hp : g.pc.val = 4 * i) (hs : steps.val = i) :
    rv32.RvGuest.run_loop g program ts steps = ok (.Ok (), after, rest) := by
  induction trace generalizing steps i with
  | nil g ts =>
    have he := List.drop_eq_nil_iff.mp hw
    have hbody := run_body_eof program g ts steps hcap (by omega)
    unfold rv32.RvGuest.run_loop
    rw [Aeneas.Std.loop.eq_1]
    dsimp only
    rw [hbody, bind_ok]
  | @cons g next after ts mid rest inst tail hstep hnext _ ih =>
    have hhead : (program.val.drop i)[0]? = some inst := by rw [hw]; rfl
    rw [List.getElem?_drop, Nat.add_zero] at hhead
    have hb := (List.getElem?_eq_some_iff.mp hhead).1
    have ht : program.val.drop (i + 1) = tail := by
      rw [← List.drop_drop, hw]
      rfl
    obtain ⟨k, hk, hbody⟩ := run_body_fetch program g next ts mid steps i inst hcap hp
      (by omega) hhead hstep
    have hpc : next.pc.val = 4 * (i + 1) := by
      rw [hnext, U32.wrapping_add_val_eq, UScalar.size_def]
      change (g.pc.val + 4) % 2^32 = _
      rw [hp, Nat.mod_eq_of_lt (by omega)]
      omega
    conv_lhs => unfold rv32.RvGuest.run_loop
    rw [Aeneas.Std.loop.eq_1]
    dsimp only
    rw [hbody, bind_ok]
    exact ih k (i + 1) ht hpc (by omega)

/-- The bounded fetch loop agrees with supplied execution when every word
succeeds, advances by four, and leaves the triple slice untouched. -/
theorem run_loop_linear_suffix (program : Slice U32) (g : rv32.RvGuest) (ts : Slice Triple)
    (steps : Usize) (i : Nat) (hcap : program.val.length ≤ 10000)
    (hi : i ≤ program.val.length) (hp : g.pc.val = 4 * i) (hs : steps.val = i)
    (step : ∀ state inst, inst ∈ program.val →
      ∃ next, rv32.RvGuest.step state inst ts = ok (.Ok (), next, ts) ∧
        next.pc = state.pc.wrapping_add 4#u32) :
    rv32.RvGuest.run_loop g program ts steps = runSupplied g ts (program.val.drop i) := by
  generalize hw : program.val.drop i = words
  induction words generalizing g i steps with
  | nil =>
    have he : program.val.length ≤ i := List.drop_eq_nil_iff.mp hw
    have hbody := run_body_eof program g ts steps hcap (by omega)
    unfold rv32.RvGuest.run_loop
    rw [Aeneas.Std.loop.eq_1]
    dsimp only
    rw [hbody, bind_ok]
    rfl
  | cons inst tail ih =>
    have hhead : (program.val.drop i)[0]? = some inst := by rw [hw]; rfl
    rw [List.getElem?_drop, Nat.add_zero] at hhead
    have hb := (List.getElem?_eq_some_iff.mp hhead).1
    have ht : program.val.drop (i + 1) = tail := by
      rw [← List.drop_drop, hw]
      rfl
    obtain ⟨next, hstep, hnext⟩ := step g inst (List.mem_of_getElem? hhead)
    obtain ⟨k, hk, hbody⟩ := run_body_fetch program g next ts ts steps i inst hcap hp (by omega) hhead hstep
    have hpc : next.pc.val = 4 * (i + 1) := by
      rw [hnext, U32.wrapping_add_val_eq, UScalar.size_def]
      change (g.pc.val + 4) % 2^32 = _
      rw [hp, Nat.mod_eq_of_lt (by omega)]
      omega
    have htail := ih next k (i + 1) (by omega) hpc (by omega) ht
    conv_lhs => unfold rv32.RvGuest.run_loop
    rw [Aeneas.Std.loop.eq_1]
    dsimp only
    rw [hbody, bind_ok, runSupplied, hstep, bind_ok]
    exact htail

theorem run_loop_xor_suffix (program : Slice U32) (g : rv32.RvGuest) (ts : Slice Triple)
    (steps : Usize) (i : Nat) (hcap : program.val.length ≤ 10000)
    (hi : i ≤ program.val.length) (hp : g.pc.val = 4 * i) (hs : steps.val = i)
    (valid : ∀ inst ∈ program.val, IsXor inst) :
    rv32.RvGuest.run_loop g program ts steps = runSupplied g ts (program.val.drop i) := by
  apply run_loop_linear_suffix program g ts steps i hcap hi hp hs
  intro state inst hm
  obtain ⟨next, hstep, hpc, _⟩ := simulate_xor_lane state inst ts (valid inst hm)
  exact ⟨next, hstep, hpc⟩

/-- From PC zero, bounded XOR programs use the same steps as the supplied
word runner, including the empty program and the exact budget boundary. -/
theorem run_xor_eq (program : Slice U32) (g : rv32.RvGuest) (ts : Slice Triple)
    (hcap : program.val.length ≤ 10000) (hp : g.pc.val = 0)
    (valid : ∀ inst ∈ program.val, IsXor inst) :
    rv32.RvGuest.run g program ts = runSupplied g ts program.val := by
  exact run_loop_xor_suffix program g ts 0#usize 0 hcap (Nat.zero_le _) hp rfl valid

theorem advancePC_val (pc : U32) (n : Nat) (hfit : pc.val + 4 * n < 2^32) :
    (advancePC pc n).val = pc.val + 4 * n := by
  induction n generalizing pc with
  | zero => simp [advancePC]
  | succ n ih =>
    have hadd : (pc.wrapping_add 4#u32).val = pc.val + 4 := by
      rw [U32.wrapping_add_val_eq, UScalar.size_def]
      change (pc.val + 4) % 2^32 = _
      exact Nat.mod_eq_of_lt (by omega)
    rw [advancePC, ih _ (by rw [hadd]; omega), hadd]
    omega

/-- The extracted guest fetches a bounded XOR-only program from PC zero.
Each party's final register file is reproduced by replaying the public
words on its initial register file. The triple slice is returned intact. -/
theorem run_xor_views (program : Slice U32) (g : rv32.RvGuest) (ts : Slice Triple)
    (hcap : program.val.length ≤ 10000) (hp : g.pc.val = 0)
    (valid : ∀ inst ∈ program.val, IsXor inst) :
    ∃ after, rv32.RvGuest.run g program ts = ok (.Ok (), after, ts) ∧
      after.pc.val = 4 * program.val.length ∧
      ∀ server, laneRegisters server after = simulateXorSequence program.val (laneRegisters server g) := by
  obtain ⟨after, hrun, hpc, hview⟩ := run_supplied_xor_views program.val g ts valid
  refine ⟨after, (run_xor_eq program g ts hcap hp valid).trans hrun, ?_, hview⟩
  rw [hpc, advancePC_val _ _ (by omega), hp, Nat.zero_add]

end MpcRef.Rv32Xor
