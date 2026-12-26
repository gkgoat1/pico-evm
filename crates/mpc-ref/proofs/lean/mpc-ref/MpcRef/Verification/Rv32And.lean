import MpcRef.Verification.Rv32Pool
import MpcRef.Verification.Rv32Public
import MpcRef.Verification.Rv32Mask
import MpcRef.Verification.BeaverBytes
import MpcRef.Verification.Rv32XorClear

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open mpc_ref

namespace MpcRef.Rv32And

/-- On the two-secret path, AND takes the indexed triple before masking or
calling the Beaver gate. This theorem describes the call sequence, not the
correctness or privacy of the gate itself. -/
theorem and_regs_private (a b : Share) (pool : rv32.Pool) (triple : Triple)
    (ha : rv32.is_public a = ok false) (hb : rv32.is_public b = ok false)
    (hread : pool.triples.val[pool.i.val]? = some triple) :
    ∃ k : Usize, k.val = pool.i.val + 1 ∧
      rv32.and_regs a b pool = (do
        let x ← rv32.mask_low32 a
        let y ← rv32.mask_low32 b
        let z ← rv32.beaver_and x y triple
        let out ← rv32.mask_low32 z
        ok (core.result.Result.Ok out, {pool with i := k})) := by
  obtain ⟨k, hk, ht⟩ := Rv32Pool.take_at pool triple hread
  exact ⟨k, hk, by
    simp [rv32.and_regs, ha, hb, ht,
      core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]⟩

/-- A private AND with an exhausted pool never reaches the gate. -/
theorem and_regs_private_end (a b : Share) (pool : rv32.Pool)
    (ha : rv32.is_public a = ok false) (hb : rv32.is_public b = ok false)
    (hi : pool.i.val = pool.triples.val.length) :
    rv32.and_regs a b pool = ok (.Err .ShortTriples, pool) := by
  simp [rv32.and_regs, ha, hb, Rv32Pool.take_end pool hi,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from]

/-- Given a valid indexed triple, the two-secret helper succeeds, consumes
exactly that entry, and reconstructs the AND of the original RV32 operands. -/
theorem and_regs_private_correct (a b : Share) (pool : rv32.Pool) (triple : Triple)
    (ha : rv32.is_public a = ok false) (hb : rv32.is_public b = ok false)
    (hread : pool.triples.val[pool.i.val]? = some triple)
    (valid : ∀ j : Fin 32, BeaverBytes.openedByte triple.c j =
      BeaverBytes.openedByte triple.a j &&& BeaverBytes.openedByte triple.b j) :
    ∃ (out : Share) (k : Usize), k.val = pool.i.val + 1 ∧
      rv32.and_regs a b pool = ok (.Ok out, {pool with i := k}) ∧
      rv32.clear_u32 out = (do
        let x ← rv32.clear_u32 a
        let y ← rv32.clear_u32 b
        ok (x &&& y)) := by
  obtain ⟨k, hk, hpath⟩ := and_regs_private a b pool triple ha hb hread
  obtain ⟨x, hx, _, hcx⟩ := Rv32Mask.mask_low32_open a
  obtain ⟨y, hy, _, hcy⟩ := Rv32Mask.mask_low32_open b
  obtain ⟨z, hz, hc⟩ := BeaverBytes.beaver_open_low32 x y triple valid
  obtain ⟨out, ho, _, hco⟩ := Rv32Mask.mask_low32_open z
  exact ⟨out, k, hk, by simp only [hpath, hx, hy, hz, ho, bind_ok],
    by rw [hco, hc, hcx, hcy]⟩

/-- With a public left operand, register AND needs no dealer entry. -/
theorem and_regs_public_left (a b : Share) (pool : rv32.Pool)
    (ha : rv32.is_public a = ok true) :
    ∃ out, rv32.and_regs a b pool = ok (.Ok out, pool) ∧
      rv32.clear_u32 out = (do
        let x ← rv32.clear_u32 a
        let y ← rv32.clear_u32 b
        ok (x &&& y)) := by
  let x := RegisterLogic.lowWord a.device ^^^ RegisterLogic.lowWord a.server
  have hx : rv32.clear_u32 a = ok x := RegisterLogic.clear_u32_correct a
  obtain ⟨out, y, hy, he, ho⟩ := ShareEncoding.and_imm_open b x
  refine ⟨out, by simp [rv32.and_regs, ha, hx, he], ?_⟩
  simp only [hx, hy, bind_ok]
  rw [ho]
  congr 1
  exact UScalar.eq_of_val_eq (congrArg BitVec.toNat (BitVec.and_comm _ _))

/-- The right public fast path is used when the left test is false. -/
theorem and_regs_public_right (a b : Share) (pool : rv32.Pool)
    (ha : rv32.is_public a = ok false) (hb : rv32.is_public b = ok true) :
    ∃ out, rv32.and_regs a b pool = ok (.Ok out, pool) ∧
      rv32.clear_u32 out = (do
        let x ← rv32.clear_u32 a
        let y ← rv32.clear_u32 b
        ok (x &&& y)) := by
  let y := RegisterLogic.lowWord b.device ^^^ RegisterLogic.lowWord b.server
  have hy : rv32.clear_u32 b = ok y := RegisterLogic.clear_u32_correct b
  obtain ⟨out, x, hx, he, ho⟩ := ShareEncoding.and_imm_open a y
  exact ⟨out, by simp [rv32.and_regs, ha, hb, hy, he], by simp only [hx, hy, bind_ok, ho]⟩

/-- Standard R-type AND encoding. -/
def IsAnd (inst : U32) : Prop :=
  inst.bv &&& 127 = 0x33 ∧ (inst.bv >>> 12) &&& 7 = 7 ∧ (inst.bv >>> 25) &&& 127 = 0

/-- The extracted register dispatch calls AND on the two decoded sources. -/
theorem op_reg_and (g : rv32.RvGuest) (inst : U32) (pool : rv32.Pool) (h : IsAnd inst) :
    rv32.RvGuest.op_reg g inst pool =
      rv32.and_regs (Rv32Xor.readField g inst 15) (Rv32Xor.readField g inst 20) pool := by
  have h3 : rv32.funct3 inst = ok 7#u32 := by
    simp [rv32.funct3, Rv32Xor.shr inst 12#i32 (by decide) (by decide)]
    exact congrArg (@UScalar.mk .U32) h.2.1
  have h7 : rv32.funct7 inst = ok 0#u32 := by
    simp [rv32.funct7, Rv32Xor.shr inst 25#i32 (by decide) (by decide)]
    exact congrArg (@UScalar.mk .U32) h.2.2
  simp [rv32.RvGuest.op_reg, Rv32Xor.rs1_of_correct, Rv32Xor.rs2_of_correct,
    Rv32Xor.index_reg, h3, h7]
  rfl

/-- Successful AND decoding retains the helper's returned pool. -/
theorem decode_and (g : rv32.RvGuest) (inst : U32) (pool used : rv32.Pool)
    (out : Share) (h : IsAnd inst)
    (he : rv32.and_regs (Rv32Xor.readField g inst 15) (Rv32Xor.readField g inst 20) pool = ok (.Ok out, used)) :
    rv32.RvGuest.decode g inst pool = ok (.Ok (.Write (.Some (Rv32Xor.regField inst 7)) out
      (g.pc.wrapping_add 4#u32)), used) := by
  have hop : rv32.opcode inst = ok 51#u32 :=
    congrArg (fun v : BitVec 32 => ok (@UScalar.mk .U32 v)) h.1
  simp [rv32.RvGuest.decode, Rv32Xor.rd_of_correct, core.num.U32.wrapping_add,
    rust_primitives.arithmetic.wrapping_add_u32, hop, op_reg_and g inst pool h, he,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch, rv32.finish]
  rfl

/-- AND exhaustion propagates through decode without producing a write. -/
theorem decode_and_short (g : rv32.RvGuest) (inst : U32) (pool : rv32.Pool)
    (h : IsAnd inst)
    (he : rv32.and_regs (Rv32Xor.readField g inst 15) (Rv32Xor.readField g inst 20) pool =
      ok (.Err .ShortTriples, pool)) :
    rv32.RvGuest.decode g inst pool = ok (.Err .ShortTriples, pool) := by
  have hop : rv32.opcode inst = ok 51#u32 :=
    congrArg (fun v : BitVec 32 => ok (@UScalar.mk .U32 v)) h.1
  simp [rv32.RvGuest.decode, Rv32Xor.rd_of_correct, core.num.U32.wrapping_add,
    rust_primitives.arithmetic.wrapping_add_u32, hop, op_reg_and g inst pool h, he,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from]
  rfl

/-- The private AND instruction uses the first triple, returns the unused
suffix and reconstructs the result of AND on the normalized operands.
The encoded result is discarded if the destination is x0. -/
theorem step_and_private (g : rv32.RvGuest) (inst : U32) (ts : Slice Triple)
    (zero : Share) (triple : Triple) (h : IsAnd inst)
    (hz : rv32.zero_share = ok zero) (hread : ts.val[0]? = some triple)
    (valid : ∀ j : Fin 32, BeaverBytes.openedByte triple.c j =
      BeaverBytes.openedByte triple.a j &&& BeaverBytes.openedByte triple.b j)
    (ha : rv32.is_public (Rv32Xor.readField {g with regs := g.regs.set 0#usize zero} inst 15) = ok false)
    (hb : rv32.is_public (Rv32Xor.readField {g with regs := g.regs.set 0#usize zero} inst 20) = ok false) :
    let before := {g with regs := g.regs.set 0#usize zero}
    let a := Rv32Xor.readField before inst 15
    let b := Rv32Xor.readField before inst 20
    let rd := Rv32Xor.regField inst 7
    ∃ (out : Share) (rest : Slice Triple), rest.val = ts.val.drop 1 ∧
      (rv32.clear_u32 out = (do
        let x ← rv32.clear_u32 a
        let y ← rv32.clear_u32 b
        ok (x &&& y))) ∧
      let regs := if rd = 0#usize then before.regs else before.regs.set rd out
      rv32.RvGuest.step g inst ts = ok (.Ok (), {g with
        regs := regs.set 0#usize zero, pc := g.pc.wrapping_add 4#u32}, rest) := by
  let before := {g with regs := g.regs.set 0#usize zero}
  let pool : rv32.Pool := ⟨ts, 0#usize⟩
  have h0 : pool.i.val = 0 := by simp [pool]
  have ht : pool.triples.val[pool.i.val]? = some triple := by simpa [pool] using hread
  obtain ⟨out, i, hi, he, hc⟩ := and_regs_private_correct
    (Rv32Xor.readField before inst 15) (Rv32Xor.readField before inst 20) pool triple ha hb ht valid
  have hi' : i.val = 1 := by rw [hi, h0]
  obtain ⟨rest, hrest, hsuffix⟩ := Rv32Pool.suffix_at ts i (by
    have hts := (List.getElem?_eq_some_iff.mp hread).1
    omega)
  exact ⟨out, rest, by simpa only [hi'] using hrest, hc,
    Rv32Xor.step_write_suffix g inst ts rest zero out {pool with i := i} hz hsuffix
      (decode_and before inst pool _ out h he)⟩

/-- A public operand selects a triple-free AND path, even on an empty pool. -/
theorem step_and_public (g : rv32.RvGuest) (inst : U32) (ts : Slice Triple)
    (zero : Share) (h : IsAnd inst) (hz : rv32.zero_share = ok zero)
    (hpublic : let before := {g with regs := g.regs.set 0#usize zero}
      let a := Rv32Xor.readField before inst 15
      let b := Rv32Xor.readField before inst 20
      rv32.is_public a = ok true ∨ (rv32.is_public a = ok false ∧ rv32.is_public b = ok true)) :
    let before := {g with regs := g.regs.set 0#usize zero}
    let a := Rv32Xor.readField before inst 15
    let b := Rv32Xor.readField before inst 20
    let rd := Rv32Xor.regField inst 7
    ∃ out : Share,
      (rv32.clear_u32 out = (do
        let x ← rv32.clear_u32 a
        let y ← rv32.clear_u32 b
        ok (x &&& y))) ∧
      let regs := if rd = 0#usize then before.regs else before.regs.set rd out
      rv32.RvGuest.step g inst ts = ok (.Ok (), {g with
        regs := regs.set 0#usize zero, pc := g.pc.wrapping_add 4#u32}, ts) := by
  let before := {g with regs := g.regs.set 0#usize zero}
  let a := Rv32Xor.readField before inst 15
  let b := Rv32Xor.readField before inst 20
  let pool : rv32.Pool := ⟨ts, 0#usize⟩
  have hs : ∃ out, rv32.and_regs a b pool = ok (.Ok out, pool) ∧
      rv32.clear_u32 out = (do
        let x ← rv32.clear_u32 a
        let y ← rv32.clear_u32 b
        ok (x &&& y)) := by
    rcases hpublic with ha | ⟨ha, hb⟩
    · exact and_regs_public_left a b pool ha
    · exact and_regs_public_right a b pool ha hb
  obtain ⟨out, he, hc⟩ := hs
  exact ⟨out, hc, Rv32Xor.step_write_no_triples g inst ts zero out hz
    (decode_and before inst pool pool out h he)⟩

/-- Successful register AND paths, with the consumed count made explicit.
The classification describes the actual public tests on normalized operands;
no claim is made that this classification is hidden from an observer. -/
def AndBudget (a b : Share) (ts : Slice Triple) (used : Nat) : Prop :=
  (used = 0 ∧ (rv32.is_public a = ok true ∨
    (rv32.is_public a = ok false ∧ rv32.is_public b = ok true))) ∨
  (used = 1 ∧ rv32.is_public a = ok false ∧ rv32.is_public b = ok false ∧
    ∃ triple, ts.val[0]? = some triple ∧
      ∀ j : Fin 32, BeaverBytes.openedByte triple.c j =
        BeaverBytes.openedByte triple.a j &&& BeaverBytes.openedByte triple.b j)

/-- Valid bitwise triples satisfy the bytewise reconstruction equation. -/
def ValidTriple (t : Triple) : Prop :=
  ∀ j : Fin 32, BeaverBytes.openedByte t.c j =
    BeaverBytes.openedByte t.a j &&& BeaverBytes.openedByte t.b j

/-- Reserving one valid entry suffices for any AND path. Public cases use none. -/
theorem budget_of_available (a b : Share) (ts : Slice Triple) (triple : Triple)
    (hread : ts.val[0]? = some triple) (valid : ValidTriple triple) :
    ∃ used : Nat, used ≤ 1 ∧ AndBudget a b ts used := by
  have ha := Rv32Public.is_public_eq a
  have hb := Rv32Public.is_public_eq b
  cases hleft : a.server.val.all (· == 0#u8) with
  | false =>
    rw [hleft] at ha
    cases hright : b.server.val.all (· == 0#u8) with
    | false =>
      rw [hright] at hb
      exact ⟨1, Nat.le_refl _, Or.inr ⟨rfl, ha, hb, triple, hread, valid⟩⟩
    | true =>
      rw [hright] at hb
      exact ⟨0, Nat.zero_le _, Or.inl ⟨rfl, Or.inr ⟨ha, hb⟩⟩⟩
  | true =>
    rw [hleft] at ha
    exact ⟨0, Nat.zero_le _, Or.inl ⟨rfl, Or.inl ha⟩⟩

/-- Both successful paths implement the same clear register transition,
with exactly the stated prefix removed from the triple slice. -/
theorem step_and_clear (g : rv32.RvGuest) (inst : U32) (ts : Slice Triple)
    (zero : Share) (used : Nat) (h : IsAnd inst) (hz : rv32.zero_share = ok zero)
    (budget : let before := {g with regs := g.regs.set 0#usize zero}
      AndBudget (Rv32Xor.readField before inst 15) (Rv32Xor.readField before inst 20) ts used) :
    ∃ (after : rv32.RvGuest) (rest : Slice Triple),
      rv32.RvGuest.step g inst ts = ok (.Ok (), after, rest) ∧
      rest.val = ts.val.drop used ∧ after.pc = g.pc.wrapping_add 4#u32 ∧
      Rv32Xor.clearRegisters after = Rv32Xor.clearBinary (· &&& ·) inst (Rv32Xor.clearRegisters g) := by
  let before := {g with regs := g.regs.set 0#usize zero}
  have lift_result (out : Share) (rest : Slice Triple)
      (hr : rest.val = ts.val.drop used)
      (hc : rv32.clear_u32 out = (do
        let x ← rv32.clear_u32 (Rv32Xor.readField before inst 15)
        let y ← rv32.clear_u32 (Rv32Xor.readField before inst 20)
        ok (x &&& y)))
      (he : let rd := Rv32Xor.regField inst 7
        let regs := if rd = 0#usize then before.regs else before.regs.set rd out
        rv32.RvGuest.step g inst ts = ok (.Ok (), {g with
          regs := regs.set 0#usize zero, pc := g.pc.wrapping_add 4#u32}, rest)) :
      ∃ after : rv32.RvGuest, rv32.RvGuest.step g inst ts = ok (.Ok (), after, rest) ∧
        after.pc = g.pc.wrapping_add 4#u32 ∧
        Rv32Xor.clearRegisters after = Rv32Xor.clearBinary (· &&& ·) inst (Rv32Xor.clearRegisters g) := by
    simp only [RegisterLogic.clear_u32_correct, bind_ok] at hc
    exact ⟨_, he, rfl, Rv32Xor.clear_binary_writeback (· &&& ·) g inst zero out hz (RustM.ok_injective hc)⟩
  change AndBudget _ _ ts used at budget
  rcases budget with ⟨rfl, hpublic⟩ | ⟨rfl, ha, hb, triple, hread, valid⟩
  · obtain ⟨out, hc, he⟩ := step_and_public g inst ts zero h hz hpublic
    have hr : ts.val = ts.val.drop 0 := by simp
    obtain ⟨after, hs, hp, hclear⟩ := lift_result out ts hr hc he
    exact ⟨after, ts, hs, hr, hp, hclear⟩
  · obtain ⟨out, rest, hr, hc, he⟩ := step_and_private g inst ts zero triple h hz hread valid ha hb
    obtain ⟨after, hs, hp, hclear⟩ := lift_result out rest hr hc he
    exact ⟨after, rest, hs, hr, hp, hclear⟩

/-- An empty pool on the private path returns before writeback, with only x0 normalized. -/
theorem step_and_short (g : rv32.RvGuest) (inst : U32) (ts : Slice Triple)
    (zero : Share) (h : IsAnd inst) (hz : rv32.zero_share = ok zero) (hempty : ts.val = [])
    (ha : rv32.is_public (Rv32Xor.readField {g with regs := g.regs.set 0#usize zero} inst 15) = ok false)
    (hb : rv32.is_public (Rv32Xor.readField {g with regs := g.regs.set 0#usize zero} inst 20) = ok false) :
    rv32.RvGuest.step g inst ts =
      ok (.Err .ShortTriples, {g with regs := g.regs.set 0#usize zero}, ts) := by
  let before := {g with regs := g.regs.set 0#usize zero}
  let pool : rv32.Pool := ⟨ts, 0#usize⟩
  have hend : pool.i.val = pool.triples.val.length := by simp [pool, hempty]
  have he := and_regs_private_end (Rv32Xor.readField before inst 15)
    (Rv32Xor.readField before inst 20) pool ha hb hend
  exact Rv32Xor.step_decode_error g inst ts zero .ShortTriples pool hz
    (decode_and_short before inst pool h he)

end MpcRef.Rv32And
