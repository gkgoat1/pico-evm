import MpcRef.Verification.ByteLogic
import MpcRef.Verification.Algebra

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open mpc_ref

namespace MpcRef.BeaverBytes

open ByteLogic (Bytes atByte xor_bytes and_bytes)

def byte (a : Bytes) (j : Fin 32) : BitVec 8 := (a.val[j.val]'(by simp)).bv

def openedByte (s : Share) (j : Fin 32) : BitVec 8 := byte s.device j ^^^ byte s.server j

private theorem byte_logic (f : U8 → U8 → U8) (a b out : Bytes)
    (h : ∀ j, out.val[j]? = atByte f a b j) (j : Fin 32) :
    byte out j = (f ⟨byte a j⟩ ⟨byte b j⟩).bv := by
  have hj (t : Bytes) : j.val < t.val.length := by simp
  have he := h j.val
  simp only [atByte, List.getElem?_eq_getElem (hj out), List.getElem?_eq_getElem (hj a),
    List.getElem?_eq_getElem (hj b), Option.bind_some, Option.map_some, Option.some.injEq] at he
  change out.val[j.val].bv = _
  rw [he]
  rfl

/-- Bytewise interpretation of the extracted Beaver AND. These are the
actual two output shares, before the RV32 low-word mask. -/
theorem beaver_lanes (x y : Share) (t : Triple) :
    ∃ out, rv32.beaver_and x y t = ok out ∧ ∀ j : Fin 32,
      let d := openedByte x j ^^^ openedByte t.a j
      let e := openedByte y j ^^^ openedByte t.b j
      byte out.device j = Algebra.beaver_share (byte t.c.device j) (byte t.a.device j) (byte t.b.device j) d e true ∧
      byte out.server j = Algebra.beaver_share (byte t.c.server j) (byte t.a.server j) (byte t.b.server j) d e false := by
  obtain ⟨xd, hxd, bxd⟩ := xor_bytes x.device t.a.device
  obtain ⟨xs, hxs, bxs⟩ := xor_bytes x.server t.a.server
  obtain ⟨d, hd, bd⟩ := xor_bytes xd xs
  obtain ⟨yd, hyd, byd⟩ := xor_bytes y.device t.b.device
  obtain ⟨ys, hys, bys⟩ := xor_bytes y.server t.b.server
  obtain ⟨e, he, be⟩ := xor_bytes yd ys
  obtain ⟨de, hde, bde⟩ := and_bytes d e
  obtain ⟨dbd, hdbd, bdbd⟩ := and_bytes d t.b.device
  obtain ⟨cdd, hcdd, bcdd⟩ := xor_bytes t.c.device dbd
  obtain ⟨ead, head, bead⟩ := and_bytes e t.a.device
  obtain ⟨cdde, hcdde, bcdde⟩ := xor_bytes cdd ead
  obtain ⟨zd, hzd, bzd⟩ := xor_bytes cdde de
  obtain ⟨dbs, hdbs, bdbs⟩ := and_bytes d t.b.server
  obtain ⟨csd, hcsd, bcsd⟩ := xor_bytes t.c.server dbs
  obtain ⟨eas, heas, beas⟩ := and_bytes e t.a.server
  obtain ⟨zs, hzs, bzs⟩ := xor_bytes csd eas
  refine ⟨⟨zd, zs⟩, ?_, ?_⟩
  · simp [rv32.beaver_and, beaver, mpc_ref.«open», mul_public,
      hxd, hxs, hd, hyd, hys, he, hde, hdbd, hcdd, head, hcdde, hzd, hdbs, hcsd, heas, hzs]
  · intro j
    have hxor (a b out : Bytes) (h : ∀ i, out.val[i]? = atByte (· ^^^ ·) a b i) :
        byte out j = byte a j ^^^ byte b j := byte_logic _ a b out h j
    have hand (a b out : Bytes) (h : ∀ i, out.val[i]? = atByte (· &&& ·) a b i) :
        byte out j = byte a j &&& byte b j := byte_logic _ a b out h j
    have hdj : byte d j = openedByte x j ^^^ openedByte t.a j := by
      rw [hxor _ _ _ bd, hxor _ _ _ bxd, hxor _ _ _ bxs]
      unfold openedByte
      ac_rfl
    have hej : byte e j = openedByte y j ^^^ openedByte t.b j := by
      rw [hxor _ _ _ be, hxor _ _ _ byd, hxor _ _ _ bys]
      unfold openedByte
      ac_rfl
    dsimp only
    rw [hxor _ _ _ bzd, hxor _ _ _ bcdde, hxor _ _ _ bcdd, hand _ _ _ bdbd, hand _ _ _ bead,
      hand _ _ _ bde, hxor _ _ _ bzs, hxor _ _ _ bcsd, hand _ _ _ bdbs, hand _ _ _ beas, hdj, hej]
    simp only [Algebra.beaver_share, ite_true, Bool.false_eq_true, ite_false, BitVec.xor_zero]
    exact ⟨by ac_rfl, by ac_rfl⟩

/-- A valid bitwise triple gives correct reconstruction of every output byte.
This is an algebraic result, not a theorem about distributed message traces. -/
theorem beaver_open_bytes (x y : Share) (t : Triple)
    (valid : ∀ j : Fin 32, openedByte t.c j = openedByte t.a j &&& openedByte t.b j) :
    ∃ out, rv32.beaver_and x y t = ok out ∧
      ∀ j : Fin 32, openedByte out j = openedByte x j &&& openedByte y j := by
  obtain ⟨out, he, hb⟩ := beaver_lanes x y t
  refine ⟨out, he, fun j => ?_⟩
  obtain ⟨hd, hs⟩ := hb j
  change byte out.device j ^^^ byte out.server j = _
  rw [hd, hs]
  exact Algebra.beaver_open_8 _ _ _ _ _ _ _ _ _ _ (valid j)

end MpcRef.BeaverBytes
