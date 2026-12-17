import MpcRef.Verification.Rv32And
import MpcRef.Verification.DealerBytes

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

end MpcRef.Rv32AndView
