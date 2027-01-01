import MpcRef.Verification.Rv32And
import MpcRef.Verification.Rv32Xor
import MpcRef.Verification.DealerBytes
import MpcRef.Verification.Rv32Immediate

open Aeneas.Std hiding namespace core alloc
open RustM mpc_ref

namespace MpcRef.Rv32AndView

open DealerBytes (Samples encodeTriple inputs incoming lanes)
open IdealDealer (select outgoing)

def observerByte (right : Bool) (s : Share) (i : Fin 32) : BitVec 8 :=
  select right (lanes s i)

/-- The local dealer shares and the two modeled directions of opening messages. -/
def messages (right : Bool) (a b : Share) (coins : Samples) (i : Fin 32) :=
  let v := incoming right a b (encodeTriple coins) i
  (v, outgoing (inputs right a b i) v)

private theorem masked_byte (s out : Share) (right : Bool) (i : Fin 32)
    (h : rv32.mask_low32 s = ok out) :
    observerByte right out i = (if i.val < 28 then 0 else observerByte right s i) := by
  obtain ⟨z, hz, hb⟩ := Rv32Mask.mask_low32_lanes s
  have he := RustM.ok_injective (hz.symm.trans h)
  subst out
  cases right
  · exact (hb i).1
  · exact (hb i).2

private theorem masked_inputs (right : Bool) (a b a' b' x y x' y' : Share)
    (h : ∀ i, inputs right a b i = inputs right a' b' i)
    (hx : rv32.mask_low32 a = ok x) (hy : rv32.mask_low32 b = ok y)
    (hx' : rv32.mask_low32 a' = ok x') (hy' : rv32.mask_low32 b' = ok y') :
    ∀ i, inputs right x y i = inputs right x' y' i := by
  intro i
  have h₁ : observerByte right a i = observerByte right a' i := congrArg Prod.fst (h i)
  have h₂ : observerByte right b i = observerByte right b' i := congrArg Prod.snd (h i)
  change (observerByte right x i, observerByte right y i) =
    (observerByte right x' i, observerByte right y' i)
  rw [masked_byte _ _ _ _ hx, masked_byte _ _ _ _ hy, masked_byte _ _ _ _ hx',
    masked_byte _ _ _ _ hy', h₁, h₂]

/-- Once both executions select private AND, a bijection on the current
ideal sample couples the modeled messages and the helper's actual output lane.
Pool availability and path selection are premises, not hidden by this theorem. -/
theorem private_helper_views (right : Bool) (a b a' b' : Share)
    (ha : rv32.is_public a = ok false) (hb : rv32.is_public b = ok false)
    (ha' : rv32.is_public a' = ok false) (hb' : rv32.is_public b' = ok false)
    (h : ∀ i, inputs right a b i = inputs right a' b' i) :
    ∃ x y x' y', rv32.mask_low32 a = ok x ∧ rv32.mask_low32 b = ok y ∧
      rv32.mask_low32 a' = ok x' ∧ rv32.mask_low32 b' = ok y' ∧
      ∃ reindex : Samples ≃ Samples, ∀ (coins : Samples) (p p' : rv32.Pool),
        p.triples.val[p.i.val]? = some (encodeTriple coins) →
        p'.triples.val[p'.i.val]? = some (encodeTriple (reindex coins)) →
        ∃ (o o' : Share) (k k' : Usize),
          k.val = p.i.val + 1 ∧ k'.val = p'.i.val + 1 ∧
          rv32.and_regs a b p = ok (.Ok o, {p with i := k}) ∧
          rv32.and_regs a' b' p' = ok (.Ok o', {p' with i := k'}) ∧
          (∀ i, messages right x y coins i = messages right x' y' (reindex coins) i) ∧
          ∀ i, observerByte right o i = observerByte right o' i := by
  obtain ⟨x, hx, _⟩ := Rv32Mask.mask_low32_lanes a
  obtain ⟨y, hy, _⟩ := Rv32Mask.mask_low32_lanes b
  obtain ⟨x', hx', _⟩ := Rv32Mask.mask_low32_lanes a'
  obtain ⟨y', hy', _⟩ := Rv32Mask.mask_low32_lanes b'
  obtain ⟨reindex, hc⟩ := DealerBytes.gate_views_coupled right x y x' y'
    (masked_inputs right a b a' b' x y x' y' h hx hy hx' hy')
  refine ⟨x, y, x', y', hx, hy, hx', hy', reindex, fun coins p p' hr hr' => ?_⟩
  obtain ⟨z, z', hz, hz', hview⟩ := hc coins
  obtain ⟨o, ho, _⟩ := Rv32Mask.mask_low32_lanes z
  obtain ⟨o', ho', _⟩ := Rv32Mask.mask_low32_lanes z'
  obtain ⟨k, hk, hp⟩ := Rv32And.and_regs_private a b p _ ha hb hr
  obtain ⟨k', hk', hp'⟩ := Rv32And.and_regs_private a' b' p' _ ha' hb' hr'
  refine ⟨o, o', k, k', hk, hk', ?_, ?_, ?_, ?_⟩
  · simpa only [hx, hy, hz, ho, Aeneas.Std.bind_ok] using hp
  · simpa only [hx', hy', hz', ho', Aeneas.Std.bind_ok] using hp'
  · intro i
    exact congrArg (fun v => (v.1, v.2.1)) (hview i)
  · intro i
    have he : observerByte right z i = observerByte right z' i := congrArg (fun v => v.2.2) (hview i)
    rw [masked_byte _ _ _ _ ho, masked_byte _ _ _ _ ho', he]

private def normalize (g : rv32.RvGuest) (zero : Share) : rv32.RvGuest :=
  {g with regs := g.regs.set 0#usize zero}

private theorem lane_eq_of_bytes (right : Bool) (a b : Share)
    (h : ∀ i, observerByte right a i = observerByte right b i) :
    Rv32Xor.lane right a = Rv32Xor.lane right b := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem (by simp)
  intro i ha _
  have hi : i < 32 := by simpa using ha
  have he := h ⟨i, hi⟩
  apply UScalar.eq_of_val_eq
  cases right <;> exact congrArg BitVec.toNat he

private theorem read_byte_eq (right : Bool) (g g' : rv32.RvGuest) (inst : U32) (shift : Nat)
    (h : Rv32Xor.laneRegisters right g = Rv32Xor.laneRegisters right g') (i : Fin 32) :
    observerByte right (Rv32Xor.readField g inst shift) i =
      observerByte right (Rv32Xor.readField g' inst shift) i := by
  have he := (Rv32Xor.laneRead right g inst shift).symm.trans
    ((congrArg (fun r : Rv32Xor.LaneRegisters =>
      r[(Rv32Xor.regField inst shift).val]?.getD Rv32Xor.zeroLane) h).trans
      (Rv32Xor.laneRead right g' inst shift))
  cases right <;> exact congrArg (fun bytes => BeaverBytes.byte bytes i) he

private def writeResult (g : rv32.RvGuest) (inst : U32) (zero out : Share) : rv32.RvGuest :=
  let before := normalize g zero
  let rd := Rv32Xor.regField inst 7
  let regs := if rd = 0#usize then before.regs else before.regs.set rd out
  {g with regs := regs.set 0#usize zero, pc := g.pc.wrapping_add 4#u32}

private theorem finish_step (g : rv32.RvGuest) (inst : U32) (zero out : Share) (ts : Slice Triple)
    (k : Usize) (h : Rv32And.IsAnd inst) (hz : rv32.zero_share = ok zero)
    (hk : k.val = 1) (hlen : 1 ≤ ts.val.length)
    (he : let before := normalize g zero
      rv32.and_regs (Rv32Xor.readField before inst 15) (Rv32Xor.readField before inst 20)
        ⟨ts, 0#usize⟩ = ok (.Ok out, ⟨ts, k⟩)) :
    ∃ rest : Slice Triple, rest.val = ts.val.drop 1 ∧
      rv32.RvGuest.step g inst ts = ok (.Ok (), writeResult g inst zero out, rest) := by
  obtain ⟨rest, hr, hs⟩ := Rv32Pool.suffix_at ts k (by omega)
  refine ⟨rest, hr.trans (congrArg (fun n => ts.val.drop n) hk), ?_⟩
  exact Rv32Xor.step_write_suffix g inst ts rest zero out ⟨ts, k⟩ hz hs
    (Rv32And.decode_and (normalize g zero) inst ⟨ts, 0#usize⟩ ⟨ts, k⟩ out h he)

/-- Conditional one-step coupling of private AND. The view includes the
modeled messages even for rd = x0; both runs return their exact pool suffix. -/
theorem private_step_views (right : Bool) (g g' : rv32.RvGuest) (inst : U32) (zero : Share)
    (hi : Rv32And.IsAnd inst) (hz : rv32.zero_share = ok zero)
    (hl : Rv32Xor.laneRegisters right g = Rv32Xor.laneRegisters right g')
    (ha : rv32.is_public (Rv32Xor.readField (normalize g zero) inst 15) = ok false)
    (hb : rv32.is_public (Rv32Xor.readField (normalize g zero) inst 20) = ok false)
    (ha' : rv32.is_public (Rv32Xor.readField (normalize g' zero) inst 15) = ok false)
    (hb' : rv32.is_public (Rv32Xor.readField (normalize g' zero) inst 20) = ok false) :
    ∃ x y x' y',
      rv32.mask_low32 (Rv32Xor.readField (normalize g zero) inst 15) = ok x ∧
      rv32.mask_low32 (Rv32Xor.readField (normalize g zero) inst 20) = ok y ∧
      rv32.mask_low32 (Rv32Xor.readField (normalize g' zero) inst 15) = ok x' ∧
      rv32.mask_low32 (Rv32Xor.readField (normalize g' zero) inst 20) = ok y' ∧
      ∃ reindex : Samples ≃ Samples, ∀ (coins : Samples) (ts ts' : Slice Triple),
        ts.val[0]? = some (encodeTriple coins) →
        ts'.val[0]? = some (encodeTriple (reindex coins)) →
        ∃ (after after' : rv32.RvGuest) (rest rest' : Slice Triple),
          rv32.RvGuest.step g inst ts = ok (.Ok (), after, rest) ∧
          rv32.RvGuest.step g' inst ts' = ok (.Ok (), after', rest') ∧
          rest.val = ts.val.drop 1 ∧ rest'.val = ts'.val.drop 1 ∧
          Rv32Xor.laneRegisters right after = Rv32Xor.laneRegisters right after' ∧
          ∀ i, messages right x y coins i = messages right x' y' (reindex coins) i := by
  have hbefore : Rv32Xor.laneRegisters right (normalize g zero) =
      Rv32Xor.laneRegisters right (normalize g' zero) := by
    simp only [normalize, Rv32Xor.laneRegisters, Array.set_val_eq, List.map_set] at *
    rw [hl]
  obtain ⟨x, y, x', y', hx, hy, hx', hy', reindex, hc⟩ :=
    private_helper_views right _ _ _ _ ha hb ha' hb' (fun i => Prod.ext
      (read_byte_eq right _ _ inst 15 hbefore i) (read_byte_eq right _ _ inst 20 hbefore i))
  refine ⟨x, y, x', y', hx, hy, hx', hy', reindex, fun coins ts ts' hread hread' => ?_⟩
  obtain ⟨o, o', k, k', hk, hk', he, he', hm, ho⟩ := hc coins ⟨ts, 0#usize⟩ ⟨ts', 0#usize⟩ hread hread'
  have hk₁ : k.val = 1 := hk
  have hk₁' : k'.val = 1 := hk'
  obtain ⟨rest, hr, hs⟩ := finish_step g inst zero o ts k hi hz hk₁
    (List.getElem?_eq_some_iff.mp hread).1 he
  obtain ⟨rest', hr', hs'⟩ := finish_step g' inst zero o' ts' k' hi hz hk₁'
    (List.getElem?_eq_some_iff.mp hread').1 he'
  refine ⟨_, _, rest, rest', hs, hs', hr, hr', ?_, hm⟩
  have hol := lane_eq_of_bytes right o o' ho
  simp only [Rv32Xor.laneRegisters] at hbefore
  by_cases hrd : Rv32Xor.regField inst 7 = 0#usize
  · simp only [writeResult, hrd, ite_true, Rv32Xor.laneRegisters, Array.set_val_eq, List.map_set]
    rw [hbefore]
  · simp only [writeResult, hrd, ite_false, Rv32Xor.laneRegisters, Array.set_val_eq, List.map_set]
    rw [hbefore, hol]

/-- Apply a disclosed clear mask to one register lane. -/
def maskLane (bytes : Aeneas.Std.Array U8 32#usize) (word : U32) : Aeneas.Std.Array U8 32#usize :=
  Aeneas.Std.Array.make 32#usize
    (List.replicate 28 (0#u8) ++ ShareEncoding.lowBytes (RegisterLogic.lowWord bytes &&& word))
    (by simp [ShareEncoding.lowBytes, BitVec.toBEBytes_length])

theorem and_imm_lane (s : Share) (word : U32) :
    ∃ out, rv32.and_imm s word = ok out ∧
      ∀ right, Rv32Xor.lane right out = maskLane (Rv32Xor.lane right s) word := by
  obtain ⟨out, he, hd, hs⟩ := Rv32Immediate.logic_encoded .and s word
  refine ⟨out, he, fun right => ?_⟩
  apply Aeneas.Std.Array.ext
  cases right
  · simpa only [Rv32Xor.lane, Bool.false_eq_true, ite_false, maskLane,
      Aeneas.Std.Array.make_val, Rv32Immediate.Logic.deviceWord] using hd
  · simpa only [Rv32Xor.lane, ite_true, maskLane,
      Aeneas.Std.Array.make_val, Rv32Immediate.Logic.serverWord] using hs

/-- The public operand choice and its authorized clear mask. -/
inductive PublicSide where
  | left | right

private def PublicSide.maskShift : PublicSide → Nat
  | .left => 15
  | .right => 20

private def PublicSide.inputShift : PublicSide → Nat
  | .left => 20
  | .right => 15

/-- The declaration must agree with the actual short-circuit tests and opened word. -/
def PublicSide.Matches (side : PublicSide) (g : rv32.RvGuest) (zero : Share) (inst word : U32) : Prop :=
  let before := normalize g zero
  let a := Rv32Xor.readField before inst 15
  let b := Rv32Xor.readField before inst 20
  (match side with
    | .left => rv32.is_public a = ok true
    | .right => rv32.is_public a = ok false ∧ rv32.is_public b = ok true) ∧
    rv32.clear_u32 (Rv32Xor.readField before inst side.maskShift) = ok word

/-- Replay a triple-free AND from the local registers and disclosed mask. -/
def replayPublic (side : PublicSide) (inst word : U32) (input : Rv32Xor.LaneRegisters) :
    Rv32Xor.LaneRegisters :=
  let before := input.set 0 Rv32Xor.zeroLane
  let src := before[(Rv32Xor.regField inst side.inputShift).val]?.getD Rv32Xor.zeroLane
  let rd := (Rv32Xor.regField inst 7).val
  if rd = 0 then before else before.set rd (maskLane src word)

theorem public_step_replay (side : PublicSide) (g : rv32.RvGuest) (inst word : U32)
    (ts : Slice Triple) (zero : Share) (hi : Rv32And.IsAnd inst) (hz : rv32.zero_share = ok zero)
    (hpub : side.Matches g zero inst word) :
    ∃ after, rv32.RvGuest.step g inst ts = ok (.Ok (), after, ts) ∧
      after.pc = g.pc.wrapping_add 4#u32 ∧ ∀ right,
      Rv32Xor.laneRegisters right after = replayPublic side inst word (Rv32Xor.laneRegisters right g) := by
  let before := normalize g zero
  let p : rv32.Pool := ⟨ts, 0#usize⟩
  obtain ⟨out, he, hlane⟩ := and_imm_lane (Rv32Xor.readField before inst side.inputShift) word
  have hh : rv32.and_regs (Rv32Xor.readField before inst 15) (Rv32Xor.readField before inst 20) p =
      ok (.Ok out, p) := by
    cases side with
    | left =>
      obtain ⟨ht, hm⟩ := hpub
      change rv32.is_public (Rv32Xor.readField before inst 15) = ok true at ht
      change rv32.clear_u32 (Rv32Xor.readField before inst 15) = ok word at hm
      change rv32.and_imm (Rv32Xor.readField before inst 20) word = ok out at he
      simp [rv32.and_regs, ht, hm, he]
    | right =>
      obtain ⟨⟨ha, hb⟩, hm⟩ := hpub
      change rv32.is_public (Rv32Xor.readField before inst 15) = ok false at ha
      change rv32.is_public (Rv32Xor.readField before inst 20) = ok true at hb
      change rv32.clear_u32 (Rv32Xor.readField before inst 20) = ok word at hm
      change rv32.and_imm (Rv32Xor.readField before inst 15) word = ok out at he
      simp [rv32.and_regs, ha, hb, hm, he]
  have step := Rv32Xor.step_write_no_triples g inst ts zero out hz
    (Rv32And.decode_and before inst p p out hi hh)
  refine ⟨writeResult g inst zero out, step, rfl, fun right => ?_⟩
  obtain ⟨z, hzero, hd, hs⟩ := Rv32Xor.zero_share_correct
  have hze : z = zero := RustM.ok_injective (hzero.symm.trans hz)
  subst z
  have hzl : Rv32Xor.lane right zero = Rv32Xor.zeroLane := by
    apply Aeneas.Std.Array.ext
    cases right <;> simp [Rv32Xor.lane, Rv32Xor.zeroLane, hd, hs]
  have hbefore : Rv32Xor.laneRegisters right before =
      (Rv32Xor.laneRegisters right g).set 0 Rv32Xor.zeroLane := by
    simp [before, normalize, Rv32Xor.laneRegisters, Aeneas.Std.Array.set_val_eq, List.map_set, hzl]
  let rd := Rv32Xor.regField inst 7
  unfold replayPublic
  rw [← hbefore]
  dsimp only
  rw [Rv32Xor.laneRead, ← hlane right]
  by_cases hr : rd.val = 0
  · have heq : rd = 0#usize := UScalar.eq_of_val_eq hr
    simp [writeResult, ← show rd = Rv32Xor.regField inst 7 from rfl, heq,
      Rv32Xor.laneRegisters, normalize, before, Aeneas.Std.Array.set_val_eq, List.map_set, hzl]
  · have hne : rd ≠ 0#usize := fun heq => hr (congrArg UScalar.val heq)
    simp only [writeResult, ← show rd = Rv32Xor.regField inst 7 from rfl, hr, hne, ite_false,
      Rv32Xor.laneRegisters, normalize, before, Aeneas.Std.Array.set_val_eq, List.map_set, hzl]
    rw [List.set_comm _ _ (show rd.val ≠ (0#usize).val from hr), List.set_set]

/-- With identical public disclosures, either observer sees the same register
transition in both executions. No claim is made about how the disclosure arose. -/
theorem public_step_views (right : Bool) (side : PublicSide) (g g' : rv32.RvGuest)
    (inst word : U32) (ts ts' : Slice Triple) (zero : Share)
    (hi : Rv32And.IsAnd inst) (hz : rv32.zero_share = ok zero)
    (hpub : side.Matches g zero inst word) (hpub' : side.Matches g' zero inst word)
    (hl : Rv32Xor.laneRegisters right g = Rv32Xor.laneRegisters right g') :
    ∃ after after',
      rv32.RvGuest.step g inst ts = ok (.Ok (), after, ts) ∧
      rv32.RvGuest.step g' inst ts' = ok (.Ok (), after', ts') ∧
      Rv32Xor.laneRegisters right after = Rv32Xor.laneRegisters right after' := by
  obtain ⟨after, hs, _, hv⟩ := public_step_replay side g inst word ts zero hi hz hpub
  obtain ⟨after', hs', _, hv'⟩ := public_step_replay side g' inst word ts' zero hi hz hpub'
  exact ⟨after, after', hs, hs', (hv right).trans
    ((congrArg (replayPublic side inst word) hl).trans (hv' right).symm)⟩

/-- The modeled incoming messages and local triple shares at each byte. -/
abbrev Incoming := Fin 32 → IdealDealer.View 8

abbrev Lane := Aeneas.Std.Array U8 32#usize

/-- The private path masks inputs before the two parties exchange messages. -/
def privateInputs (a b : Lane) (i : Fin 32) : BitVec 8 × BitVec 8 :=
  if i.val < 28 then (0, 0) else (BeaverBytes.byte a i, BeaverBytes.byte b i)

def replayOutgoing (a b : Lane) (v : Incoming) (i : Fin 32) : BitVec 8 × BitVec 8 :=
  outgoing (privateInputs a b i) (v i)

/-- The output mask clears the upper bytes after applying the local gate update. -/
def replayPrivateLane (right : Bool) (a b : Lane) (v : Incoming) : Lane :=
  Aeneas.Std.Array.make 32#usize (List.ofFn fun i : Fin 32 =>
    (⟨if i.val < 28 then 0 else IdealDealer.localResult right (privateInputs a b i) (v i)⟩ : U8))

private theorem masked_inputs_local (right : Bool) (a b x y : Share)
    (hx : rv32.mask_low32 a = ok x) (hy : rv32.mask_low32 b = ok y) (i : Fin 32) :
    inputs right x y i = privateInputs (Rv32Xor.lane right a) (Rv32Xor.lane right b) i := by
  change (observerByte right x i, observerByte right y i) = _
  rw [masked_byte a x right i hx, masked_byte b y right i hy]
  by_cases h : i.val < 28
  · simp only [privateInputs, h, ite_true]
  · simp only [privateInputs, h, ite_false]
    cases right <;> rfl

/-- One private helper call can be replayed from the observer's own operands and
modeled incoming view. The caller still supplies the actual private-path tests. -/
theorem private_helper_replay (a b : Share) (p : rv32.Pool) (coins : Samples)
    (ha : rv32.is_public a = ok false) (hb : rv32.is_public b = ok false)
    (hr : p.triples.val[p.i.val]? = some (encodeTriple coins)) :
    ∃ x y o k, rv32.mask_low32 a = ok x ∧ rv32.mask_low32 b = ok y ∧
      k.val = p.i.val + 1 ∧ rv32.and_regs a b p = ok (.Ok o, {p with i := k}) ∧
      ∀ right,
        let v := incoming right x y (encodeTriple coins)
        Rv32Xor.lane right o = replayPrivateLane right (Rv32Xor.lane right a) (Rv32Xor.lane right b) v ∧
        ∀ i, (messages right x y coins i).2 = replayOutgoing (Rv32Xor.lane right a) (Rv32Xor.lane right b) v i := by
  obtain ⟨x, hx, _⟩ := Rv32Mask.mask_low32_lanes a
  obtain ⟨y, hy, _⟩ := Rv32Mask.mask_low32_lanes b
  obtain ⟨z, hz, hlocal⟩ := DealerBytes.beaver_local_result x y coins
  obtain ⟨o, ho, _⟩ := Rv32Mask.mask_low32_lanes z
  obtain ⟨k, hk, hep⟩ := Rv32And.and_regs_private a b p _ ha hb hr
  refine ⟨x, y, o, k, hx, hy, hk, by simpa only [hx, hy, hz, ho, bind_ok] using hep, ?_⟩
  intro right
  dsimp only
  refine ⟨?_, fun i => ?_⟩
  · apply Aeneas.Std.Array.ext
    apply List.ext_getElem (by simp)
    intro j hj _
    have hj32 : j < 32 := by simpa using hj
    let i : Fin 32 := ⟨j, hj32⟩
    have he : observerByte right z i = IdealDealer.localResult right (inputs right x y i)
        (incoming right x y (encodeTriple coins) i) := by
      rw [DealerBytes.incoming_matches]
      exact hlocal i right
    have hbyte := masked_byte z o right i ho
    rw [he, masked_inputs_local right a b x y hx hy i] at hbyte
    have lookup (f : Fin 32 → U8) : (List.ofFn f)[j]'(by simpa only [List.length_ofFn] using hj32) = f i := List.getElem_ofFn _
    apply UScalar.eq_of_val_eq
    unfold replayPrivateLane
    simp only [Aeneas.Std.Array.make_val, lookup]
    change (BeaverBytes.byte (Rv32Xor.lane right o) i).toNat = _
    cases right <;> exact congrArg BitVec.toNat hbyte
  · change outgoing (inputs right x y i) _ = outgoing (privateInputs _ _ i) _
    rw [masked_inputs_local right a b x y hx hy i]

/-- The actual extracted tests select the private path after x0 normalization. -/
def PrivateMatches (g : rv32.RvGuest) (zero : Share) (inst : U32) : Prop :=
  rv32.is_public (Rv32Xor.readField (normalize g zero) inst 15) = ok false ∧
  rv32.is_public (Rv32Xor.readField (normalize g zero) inst 20) = ok false

private def normalizedLanes (rs : Rv32Xor.LaneRegisters) : Rv32Xor.LaneRegisters :=
  rs.set 0 Rv32Xor.zeroLane

private def readLane (rs : Rv32Xor.LaneRegisters) (inst : U32) (shift : Nat) : Lane :=
  rs[(Rv32Xor.regField inst shift).val]?.getD Rv32Xor.zeroLane

/-- Local register replay for an AND that consumed one ideal entry. -/
def replayPrivate (right : Bool) (inst : U32) (rs : Rv32Xor.LaneRegisters) (v : Incoming) :
    Rv32Xor.LaneRegisters :=
  let before := normalizedLanes rs
  let rd := (Rv32Xor.regField inst 7).val
  if rd = 0 then before else before.set rd
    (replayPrivateLane right (readLane before inst 15) (readLane before inst 20) v)

/-- Compute the outgoing messages from the same local registers and incoming view. -/
def replayPrivateOutgoing (inst : U32) (rs : Rv32Xor.LaneRegisters) (v : Incoming)
    (i : Fin 32) : BitVec 8 × BitVec 8 :=
  let before := normalizedLanes rs
  replayOutgoing (readLane before inst 15) (readLane before inst 20) v i

private theorem lane_zero (zero : Share) (hz : rv32.zero_share = ok zero) (right : Bool) :
    Rv32Xor.lane right zero = Rv32Xor.zeroLane := by
  obtain ⟨z, he, hd, hs⟩ := Rv32Xor.zero_share_correct
  have h : z = zero := RustM.ok_injective (he.symm.trans hz)
  subst z
  apply Aeneas.Std.Array.ext
  cases right <;> simp [Rv32Xor.lane, Rv32Xor.zeroLane, hd, hs]

private theorem normalized_lanes_eq (g : rv32.RvGuest) (zero : Share)
    (hz : rv32.zero_share = ok zero) (right : Bool) :
    normalizedLanes (Rv32Xor.laneRegisters right g) = Rv32Xor.laneRegisters right (normalize g zero) := by
  simp [normalizedLanes, normalize, Rv32Xor.laneRegisters, Aeneas.Std.Array.set_val_eq,
    List.map_set, lane_zero zero hz right]

/-- The observer replays the extracted post-step register file and modeled
outgoing messages. The private instruction returns the suffix after one entry. -/
theorem private_step_replay (g : rv32.RvGuest) (inst : U32) (ts : Slice Triple)
    (zero : Share) (coins : Samples) (hi : Rv32And.IsAnd inst) (hz : rv32.zero_share = ok zero)
    (hp : PrivateMatches g zero inst) (hr : ts.val[0]? = some (encodeTriple coins)) :
    ∃ (x y : Share) (after : rv32.RvGuest) (rest : Slice Triple),
      rv32.mask_low32 (Rv32Xor.readField (normalize g zero) inst 15) = ok x ∧
      rv32.mask_low32 (Rv32Xor.readField (normalize g zero) inst 20) = ok y ∧
      rv32.RvGuest.step g inst ts = ok (.Ok (), after, rest) ∧
      after.pc = g.pc.wrapping_add 4#u32 ∧ rest.val = ts.val.drop 1 ∧
      ∀ right,
        let v := incoming right x y (encodeTriple coins)
        let rs := Rv32Xor.laneRegisters right g
        Rv32Xor.laneRegisters right after = replayPrivate right inst rs v ∧
        ∀ i, (messages right x y coins i).2 = replayPrivateOutgoing inst rs v i := by
  let before := normalize g zero
  obtain ⟨x, y, out, k, hx, hy, hk, he, hl⟩ := private_helper_replay
    (Rv32Xor.readField before inst 15) (Rv32Xor.readField before inst 20)
    ⟨ts, 0#usize⟩ coins hp.1 hp.2 hr
  obtain ⟨rest, hrest, hstep⟩ := finish_step g inst zero out ts k hi hz hk
    (List.getElem?_eq_some_iff.mp hr).1 he
  refine ⟨x, y, _, rest, hx, hy, hstep, rfl, hrest, fun right => ?_⟩
  obtain ⟨hout, hsend⟩ := hl right
  have hbefore := normalized_lanes_eq g zero hz right
  have hzero := lane_zero zero hz right
  dsimp only
  refine ⟨?_, fun i => ?_⟩
  · unfold replayPrivate
    simp only [hbefore, readLane, Rv32Xor.laneRead]
    by_cases hr : (Rv32Xor.regField inst 7).val = 0
    · have heq : Rv32Xor.regField inst 7 = 0#usize := UScalar.eq_of_val_eq hr
      simp [writeResult, heq, normalize, Rv32Xor.laneRegisters,
        Aeneas.Std.Array.set_val_eq, List.map_set, hzero]
    · have hne : Rv32Xor.regField inst 7 ≠ 0#usize := fun heq => hr (congrArg UScalar.val heq)
      simp only [writeResult, hne, hr, ite_false, normalize, Rv32Xor.laneRegisters,
        Aeneas.Std.Array.set_val_eq, List.map_set, hzero]
      rw [List.set_comm _ _ (show (Rv32Xor.regField inst 7).val ≠ (0#usize).val from hr), List.set_set]
      exact congrArg (List.set _ _) hout
  · simpa only [replayPrivateOutgoing, hbefore, readLane, Rv32Xor.laneRead] using hsend i

/-- For fixed masked operands, the incoming view is a bijective change
of coordinates on the ideal dealer's independent samples. -/
def incomingEquiv (right : Bool) (x y : Share) : Samples ≃ Incoming where
  toFun coins i := IdealDealer.viewEquiv right (inputs (!right) x y i) (coins i)
  invFun v i := (IdealDealer.viewEquiv right (inputs (!right) x y i)).symm (v i)
  left_inv coins := by
    funext i
    exact (IdealDealer.viewEquiv right (inputs (!right) x y i)).symm_apply_apply (coins i)
  right_inv v := by
    funext i
    exact (IdealDealer.viewEquiv right (inputs (!right) x y i)).apply_symm_apply (v i)

theorem incomingEquiv_apply (right : Bool) (x y : Share) (coins : Samples) :
    incomingEquiv right x y coins = incoming right x y (encodeTriple coins) := by
  funext i
  exact (IdealDealer.viewEquiv_apply right (inputs (!right) x y i) (coins i)).trans
    (DealerBytes.incoming_matches right x y coins i).symm

/-- On a fixed private path the observer can sample the incoming view directly,
then replay the register update and outgoing messages using only local state.
The bijection is on a single fresh sample, with the entry state held fixed. -/
theorem private_step_sampling (right : Bool) (g : rv32.RvGuest) (inst : U32) (zero : Share)
    (hi : Rv32And.IsAnd inst) (hz : rv32.zero_share = ok zero) (hp : PrivateMatches g zero inst) :
    ∃ x y, rv32.mask_low32 (Rv32Xor.readField (normalize g zero) inst 15) = ok x ∧
      rv32.mask_low32 (Rv32Xor.readField (normalize g zero) inst 20) = ok y ∧
      ∃ e : Samples ≃ Incoming,
        (∀ coins, e coins = incoming right x y (encodeTriple coins)) ∧
        ∀ (coins : Samples) (ts : Slice Triple), ts.val[0]? = some (encodeTriple coins) →
          ∃ after rest, rv32.RvGuest.step g inst ts = ok (.Ok (), after, rest) ∧
            after.pc = g.pc.wrapping_add 4#u32 ∧ rest.val = ts.val.drop 1 ∧
            let rs := Rv32Xor.laneRegisters right g
            Rv32Xor.laneRegisters right after = replayPrivate right inst rs (e coins) ∧
            ∀ i, (messages right x y coins i).2 = replayPrivateOutgoing inst rs (e coins) i := by
  obtain ⟨x, hx, _⟩ := Rv32Mask.mask_low32_lanes (Rv32Xor.readField (normalize g zero) inst 15)
  obtain ⟨y, hy, _⟩ := Rv32Mask.mask_low32_lanes (Rv32Xor.readField (normalize g zero) inst 20)
  refine ⟨x, y, hx, hy, incomingEquiv right x y, incomingEquiv_apply right x y, ?_⟩
  intro coins ts hr
  obtain ⟨x', y', after, rest, hx', hy', hs, hpc, hrest, hview⟩ :=
    private_step_replay g inst ts zero coins hi hz hp hr
  have ex : x' = x := RustM.ok_injective (hx'.symm.trans hx)
  have ey : y' = y := RustM.ok_injective (hy'.symm.trans hy)
  subst x' y'
  refine ⟨after, rest, hs, hpc, hrest, ?_⟩
  simpa only [incomingEquiv_apply] using hview right

end MpcRef.Rv32AndView
