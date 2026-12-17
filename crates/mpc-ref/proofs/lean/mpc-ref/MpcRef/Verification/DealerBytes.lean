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

end MpcRef.DealerBytes
