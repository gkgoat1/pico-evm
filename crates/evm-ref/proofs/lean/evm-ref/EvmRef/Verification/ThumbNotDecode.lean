module

public import EvmRef.Verification.XorReference
public import EvmRef.Verification.AddReference
public import EvmRef.Verification.StopRefinement

@[expose] public section

namespace PicoEvm.ThumbNotDecode

open PicoEvm.AddReference
open PicoEvm.XorReference

def onesWord : WordBytes := Aeneas.Std.Array.repeat 32#usize 255#u8

theorem bytes_ones : bytes onesWord = List.replicate 32 (255 : BitVec 8) := by
  unfold onesWord bytes
  simp [Aeneas.Std.Array.repeat]

theorem hbproof (b : Aeneas.Std.U8) : 255 - b.bv.toNat ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.U8 :=
  Nat.sub_le _ _

theorem ziprep {α β} (xs : List α) (b : β) (n : Nat) (h : xs.length = n) :
    xs.zip (List.replicate n b) = xs.map fun x => (x, b) := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have hxs : xs.length = n := by simpa using h
      rw [List.replicate_succ, List.zip_cons_cons, ih n hxs]
      simp

/-- Complemented bytes are XOR with the all-ones word bytewise. -/
theorem complement_xor (top : WordBytes) :
    (top.val.map fun b => Aeneas.Std.U8.ofNat (255 - b.bv.toNat) (hbproof b)).map Aeneas.Std.U8.bv
      = xorBytes (bytes top) (bytes onesWord) := by
  rw [xorBytes, bytes_ones, ziprep (bytes top) 255 32 (by simp [PicoEvm.AddReference.bytes])]
  rw [List.map_map]
  refine List.ext_getElem (by simp [List.length_map, PicoEvm.AddReference.bytes]) (fun i h1 h2 => ?_)
  have h255 : (255 : BitVec 8) = BitVec.allOnes 8 := by decide
  rw [List.getElem_map, List.getElem_map]
  simp only [List.getElem_map]
  simp
  unfold PicoEvm.AddReference.bytes at ⊢
  rw [List.getElem_map]
  have hi : i < top.val.length := by simpa [List.length_map, PicoEvm.AddReference.size] using h1
  set hb := top.val[i]'(hi) with hhb
  have hv : hb.bv.toNat = ↑hb := Aeneas.Std.U8.bv_toNat hb
  rw [← hv]
  have hbyte : BitVec.ofNat 8 (255 - hb.bv.toNat) = (255 : BitVec 8) - hb.bv := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, BitVec.toNat_sub]
    have := hb.bv.isLt
    omega
  rw [hbyte]
  have hcomp : (255 : BitVec 8) - hb.bv = ~~~ hb.bv := by
    rw [h255, BitVec.not_eq_neg_add hb.bv]
    have h2 : BitVec.allOnes 8 - hb.bv = -1#8 - hb.bv := by rw [← BitVec.neg_one_eq_allOnes]
    rw [h2]
    have h3 : -1#8 - hb.bv = -(hb.bv + 1#8) := by rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_comm, ← BitVec.sub_eq_add_neg]
    rw [h3, BitVec.neg_add]
  rw [hcomp]
  exact ((by rw [h255, BitVec.xor_allOnes]) : hb.bv ^^^ (255 : BitVec 8) = ~~~ hb.bv).symm

/-- The complemented word decodes to the 256-bit bitwise complement. -/
def complementWord (top : WordBytes) : WordBytes :=
  Aeneas.Std.Array.from (top.val.map fun b => Aeneas.Std.U8.ofNat (255 - b.bv.toNat) (hbproof b))
    (by simpa using top.property)

theorem decode_complement (top : WordBytes) :
    AddReference.decode (complementWord top) =
      ~~~ AddReference.decode top := by
  obtain ⟨wx, hwx, hxdecode⟩ := xor_word_word top onesWord
  have hd : AddReference.decode wx = ~~~ AddReference.decode top := by
    rw [hxdecode]
    unfold onesWord
    rw [PicoEvm.StopRefinement.ones_decode, PicoEvm.StopRefinement.xor_allOnes]
  obtain ⟨wy, hrwy, hbyteswy⟩ := xor_word_agrees top onesWord
  have hwxeq : wx = wy := Aeneas.Std.RustM.ok_injective (hwx.symm.trans hrwy)
  rw [← hwxeq] at hbyteswy
  have he : AddReference.bytes (complementWord top)
      = AddReference.bytes wx := by
    have h1 : AddReference.bytes (complementWord top)
        = xorBytes (bytes top) (bytes onesWord) := by
      simp only [AddReference.bytes, complementWord, Aeneas.Std.Array.from_val]
      exact complement_xor top
    rw [h1, hbyteswy]
  unfold AddReference.decode
  rw [he]
  exact hd

/-- A word decoding to the complement has exactly the complemented bytes. -/
theorem bytes_complement_eq {top w : WordBytes}
    (h : AddReference.decode w = ~~~ AddReference.decode top) :
    AddReference.bytes w = AddReference.bytes (complementWord top) :=
  PicoEvm.StopRefinement.decode_inj (h.trans (decode_complement top).symm)

/-- The `U8.ofNat` complement matches BitVec subtraction. -/
theorem byte_compl (b : Aeneas.Std.U8) (h : 255 - b.bv.toNat ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.U8) :
    Aeneas.Std.U8.bv (Aeneas.Std.U8.ofNat (255 - b.bv.toNat) h) = (255 : BitVec 8) - b.bv := by
  simp only [Aeneas.Std.U8.ofNat_bv]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_sub, Aeneas.Std.U8.bv_toNat]
  have hb : b.val ≤ 255 := by have := b.hBounds; simp at this; omega
  have hpow : 2 ^ Aeneas.Std.UScalarTy.U8.numBits = 256 := by
    rw [Aeneas.Std.UScalarTy.U8_numBits_eq]; decide
  have hmax : BitVec.toNat (255#8) = 255 := by decide
  change (255 - b.val) % 2 ^ Aeneas.Std.UScalarTy.U8.numBits =
    (2 ^ Aeneas.Std.UScalarTy.U8.numBits - b.val + BitVec.toNat (255#8)) % 2 ^ Aeneas.Std.UScalarTy.U8.numBits
  rw [hpow, hmax]
  have heq : 256 - b.val + 255 = 256 + (255 - b.val) := by omega
  rw [heq, Nat.add_mod_left]
