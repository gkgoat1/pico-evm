import MpcRef.Verification.BeaverBytes
import MpcRef.Verification.IdealDealer

open Aeneas.Std
open RustM

namespace MpcRef.DealerBytes

open BeaverBytes (byte openedByte)
open IdealDealer (Coins triple select view outgoing localResult)
open BitwiseCircuit (Shared reveal andShares)

/-- One independent ideal sample per byte. -/
abbrev Samples := Fin 32 → Coins 8

/-- Encode the lanes in exactly the byte order read by the extracted gate. -/
def encode (s : Fin 32 → Shared 8) : mpc_ref.Share :=
  ⟨Array.make 32#usize (List.ofFn fun i => (⟨(s i).1⟩ : U8)),
   Array.make 32#usize (List.ofFn fun i => (⟨(s i).2⟩ : U8))⟩

def lanes (s : mpc_ref.Share) (i : Fin 32) : Shared 8 :=
  (byte s.device i, byte s.server i)

theorem lanes_encode (s : Fin 32 → Shared 8) (i : Fin 32) : lanes (encode s) i = s i := by
  rcases i with ⟨i, hi⟩
  have lookup (f : Fin 32 → U8) :
      (List.ofFn f)[i]'(by simpa only [List.length_ofFn] using hi) = f ⟨i, hi⟩ :=
    List.getElem_ofFn _
  apply Prod.ext
  · exact congrArg UScalar.bv (lookup fun j => ⟨(s j).1⟩)
  · exact congrArg UScalar.bv (lookup fun j => ⟨(s j).2⟩)

/-- Encode the pointwise ideal bitwise triple in the extracted Rust type. -/
def encodeTriple (coins : Samples) : mpc_ref.Triple :=
  ⟨encode fun i => (triple (coins i)).a,
   encode fun i => (triple (coins i)).b,
   encode fun i => (triple (coins i)).c⟩

theorem encoded_valid (coins : Samples) (i : Fin 32) :
    openedByte (encodeTriple coins).c i =
      openedByte (encodeTriple coins).a i &&& openedByte (encodeTriple coins).b i := by
  change reveal (lanes (encodeTriple coins).c i) =
    reveal (lanes (encodeTriple coins).a i) &&& reveal (lanes (encodeTriple coins).b i)
  simp only [encodeTriple, lanes_encode]
  exact (triple (coins i)).valid

/-- Encode the dealer's samples in order, without reading or generating any coins. -/
def encodePool {n : Nat} (coins : Fin n → Samples) (hn : n ≤ Usize.max) : Slice mpc_ref.Triple :=
  Slice.from (List.ofFn fun i => encodeTriple (coins i)) (by simpa using hn)

@[simp] theorem encodePool_length {n : Nat} (coins : Fin n → Samples) (hn : n ≤ Usize.max) :
    (encodePool coins hn).val.length = n := by
  simp [encodePool]

theorem encodePool_valid {n : Nat} (coins : Fin n → Samples) (hn : n ≤ Usize.max)
    (t : mpc_ref.Triple) (ht : t ∈ (encodePool coins hn).val) (i : Fin 32) :
    openedByte t.c i = openedByte t.a i &&& openedByte t.b i := by
  simp only [encodePool, Slice.from_val] at ht
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
  exact encoded_valid (coins j) i

/-- The extracted gate implements the same pair of byte updates as the ideal gate. -/
theorem beaver_matches (x y : mpc_ref.Share) (coins : Samples) :
    ∃ out, mpc_ref.rv32.beaver_and x y (encodeTriple coins) = ok out ∧ ∀ i,
      lanes out i = andShares (lanes x i) (lanes y i) (triple (coins i)) := by
  obtain ⟨out, he, hl⟩ := BeaverBytes.beaver_lanes x y (encodeTriple coins)
  refine ⟨out, he, fun i => ?_⟩
  have hb := hl i
  change (lanes out i).1 = Algebra.beaver_share (lanes (encodeTriple coins).c i).1
    (lanes (encodeTriple coins).a i).1 (lanes (encodeTriple coins).b i).1
    (reveal (lanes x i) ^^^ reveal (lanes (encodeTriple coins).a i))
    (reveal (lanes y i) ^^^ reveal (lanes (encodeTriple coins).b i)) true ∧
    (lanes out i).2 = Algebra.beaver_share (lanes (encodeTriple coins).c i).2
    (lanes (encodeTriple coins).a i).2 (lanes (encodeTriple coins).b i).2
    (reveal (lanes x i) ^^^ reveal (lanes (encodeTriple coins).a i))
    (reveal (lanes y i) ^^^ reveal (lanes (encodeTriple coins).b i)) false at hb
  simp only [encodeTriple, lanes_encode] at hb
  exact Prod.ext hb.1 hb.2

/-- Each party's honest local protocol returns its lane of the extracted output. -/
theorem beaver_local_result (x y : mpc_ref.Share) (coins : Samples) :
    ∃ out, mpc_ref.rv32.beaver_and x y (encodeTriple coins) = ok out ∧ ∀ i right,
      select right (lanes out i) =
        localResult right (select right (lanes x i), select right (lanes y i))
          (view right (select (!right) (lanes x i), select (!right) (lanes y i)) (coins i)) := by
  obtain ⟨out, he, hl⟩ := beaver_matches x y coins
  refine ⟨out, he, fun i right => ?_⟩
  rw [hl i]
  exact (IdealDealer.localResult_correct right (coins i) (lanes x i) (lanes y i)).symm

def inputs (right : Bool) (x y : mpc_ref.Share) (i : Fin 32) : BitVec 8 × BitVec 8 :=
  (select right (lanes x i), select right (lanes y i))

/-- A modeled incoming view at a byte position, using the extracted input
and triple representations. `beaver_and` itself does not record a trace. -/
def incoming (right : Bool) (x y : mpc_ref.Share) (t : mpc_ref.Triple) (i : Fin 32) :
    IdealDealer.View 8 :=
  ((select right (lanes t.a i), select right (lanes t.b i), select right (lanes t.c i)),
    IdealMasks.openings (inputs (!right) x y i)
      (select (!right) (lanes t.a i), select (!right) (lanes t.b i)))

theorem incoming_matches (right : Bool) (x y : mpc_ref.Share) (coins : Samples) (i : Fin 32) :
    incoming right x y (encodeTriple coins) i = view right (inputs (!right) x y i) (coins i) := by
  unfold incoming view
  rw [IdealDealer.observerCoordinates_triple]
  simp only [encodeTriple, lanes_encode]

/-- Independent uniform byte coins couple the whole modeled gate view, including
both directions of messages and the observer's extracted output lane. This is
conditional on running the gate, not a claim about the RV32 public tests. -/
theorem gate_views_coupled (right : Bool) (x y x' y' : mpc_ref.Share)
    (hinputs : ∀ i, inputs right x y i = inputs right x' y' i) :
    ∃ reindex : Samples ≃ Samples, ∀ coins, ∃ out out',
      mpc_ref.rv32.beaver_and x y (encodeTriple coins) = ok out ∧
      mpc_ref.rv32.beaver_and x' y' (encodeTriple (reindex coins)) = ok out' ∧ ∀ i,
        let v := incoming right x y (encodeTriple coins) i
        let v' := incoming right x' y' (encodeTriple (reindex coins)) i
        (v, outgoing (inputs right x y i) v, select right (lanes out i)) =
          (v', outgoing (inputs right x' y' i) v', select right (lanes out' i)) := by
  let e (i : Fin 32) := (IdealDealer.viewEquiv right (inputs (!right) x y i)).trans
    (IdealDealer.viewEquiv right (inputs (!right) x' y' i)).symm
  refine ⟨⟨fun s i => e i (s i), fun s i => (e i).symm (s i), ?_, ?_⟩, ?_⟩
  · intro s; funext i; exact (e i).symm_apply_apply (s i)
  · intro s; funext i; exact (e i).apply_symm_apply (s i)
  · intro coins
    let coins' : Samples := fun i => e i (coins i)
    obtain ⟨out, he, ho⟩ := beaver_local_result x y coins
    obtain ⟨out', he', ho'⟩ := beaver_local_result x' y' coins'
    refine ⟨out, out', he, he', fun i => ?_⟩
    have hv : view right (inputs (!right) x' y' i) (coins' i) =
        view right (inputs (!right) x y i) (coins i) := by
      rw [← IdealDealer.viewEquiv_apply, ← IdealDealer.viewEquiv_apply]
      exact (IdealDealer.viewEquiv right (inputs (!right) x' y' i)).apply_symm_apply _
    change (incoming right x y (encodeTriple coins) i,
        outgoing (inputs right x y i) (incoming right x y (encodeTriple coins) i),
        select right (lanes out i)) =
      (incoming right x' y' (encodeTriple coins') i,
        outgoing (inputs right x' y' i) (incoming right x' y' (encodeTriple coins') i),
        select right (lanes out' i))
    have hm : incoming right x' y' (encodeTriple coins') i =
        incoming right x y (encodeTriple coins) i :=
      (incoming_matches right x' y' coins' i).trans (hv.trans (incoming_matches right x y coins i).symm)
    have result (a b : mpc_ref.Share) (s : Samples) (o : mpc_ref.Share)
        (h : select right (lanes o i) = localResult right (inputs right a b i)
          (view right (inputs (!right) a b i) (s i))) :
        select right (lanes o i) = localResult right (inputs right a b i)
          (incoming right a b (encodeTriple s) i) := by
      rw [incoming_matches]; exact h
    rw [result x y coins out (ho i right), result x' y' coins' out' (ho' i right), hm, hinputs i]

end MpcRef.DealerBytes
