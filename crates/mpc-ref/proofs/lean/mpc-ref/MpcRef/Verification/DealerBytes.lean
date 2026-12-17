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

end MpcRef.DealerBytes
