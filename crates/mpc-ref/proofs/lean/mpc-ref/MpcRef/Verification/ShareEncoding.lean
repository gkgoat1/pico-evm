module

public import MpcRef.Verification.RegisterLogic

@[expose] public section
open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM

namespace MpcRef.ShareEncoding

private theorem u32_bv_injective : Function.Injective (fun x : U32 => x.bv) := by
  intro a b h
  cases a; cases b
  exact congrArg UScalar.mk h

/-- The four low bytes are the big-endian encoding of a 32-bit word. -/
def lowBytes (v : U32) : List U8 := v.bv.toBEBytes.map UScalar.mk

private theorem lowBytes_len (v : U32) : (lowBytes v).length = 4 := by
  simp [lowBytes, BitVec.toBEBytes_length]

private theorem lowBytes_four (v : U32) : ∃ a b c d, lowBytes v = [a, b, c, d] := by
  have h := lowBytes_len v
  generalize lowBytes v = bs at h ⊢
  rcases bs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, es⟩⟩⟩⟩⟩ <;> simp_all

private theorem toBytes_val (v : U32) : (Std.core.num.U32.to_be_bytes v).val = lowBytes v := by
  simp [Std.core.num.U32.to_be_bytes, lowBytes]

private theorem encode_correct (v : U32) :
    ∃ a, mpc_ref.rv32.encode_u32 v = ok a ∧ a.val = List.replicate 28 (0#u8) ++ lowBytes v := by
  obtain ⟨b₀, b₁, b₂, b₃, h⟩ := lowBytes_four v
  have hto := (toBytes_val v).trans h
  unfold mpc_ref.rv32.encode_u32
  simp [core.num.U32.to_be_bytes, rust_primitives.arithmetic.to_be_bytes_u32,
    Array.index_usize, hto, h, Array.make]

/-- The extracted share constructor places the two supplied words in the
last four bytes and leaves every high byte zero. -/
theorem from_u32_shares_correct (d s : U32) :
    ∃ out : mpc_ref.Share, mpc_ref.rv32.from_u32_shares d s = ok out ∧
      out.device.val = List.replicate 28 (0#u8) ++ lowBytes d ∧
      out.server.val = List.replicate 28 (0#u8) ++ lowBytes s := by
  obtain ⟨ad, hd, hd'⟩ := encode_correct d
  obtain ⟨sv, hs, hs'⟩ := encode_correct s
  exact ⟨⟨ad, sv⟩, by simp [mpc_ref.rv32.from_u32_shares, hd, hs], hd', hs'⟩

/-- Opening the extracted constructor gives XOR of the two words. -/
theorem from_u32_shares_open (d s : U32) :
    ∃ out : mpc_ref.Share, mpc_ref.rv32.from_u32_shares d s = ok out ∧
      mpc_ref.rv32.clear_u32 out = ok (d ^^^ s) := by
  obtain ⟨out, ho, hd, hs⟩ := from_u32_shares_correct d s
  refine ⟨out, ho, ?_⟩
  rw [MpcRef.RegisterLogic.clear_u32_correct]
  have hdecode (a : Array U8 32#usize) (v : U32)
      (h : a.val = List.replicate 28 (0#u8) ++ lowBytes v) : MpcRef.RegisterLogic.lowWord a = v := by
    obtain ⟨b₀, b₁, b₂, b₃, hb⟩ := lowBytes_four v
    have hlo := (toBytes_val v).trans hb
    have hh : MpcRef.RegisterLogic.lowWord a = Std.core.num.U32.from_be_bytes (Std.core.num.U32.to_be_bytes v) := by
      unfold MpcRef.RegisterLogic.lowWord
      congr 1
      apply Aeneas.Std.Array.ext
      simp [h, hb, hlo, Array.make]
    rw [hh]
    let y := Std.core.num.U32.from_be_bytes (Std.core.num.U32.to_be_bytes v)
    change y = v
    have he : y.bv.toNat = v.bv.toNat := by
      change (BitVec.fromBEBytes (List.map U8.bv (Std.core.num.U32.to_be_bytes v).val)).toNat = _
      rw [toBytes_val]
      unfold lowBytes
      rw [List.map_map]
      have hId : U8.bv ∘ (@UScalar.mk .U8) = id := rfl
      rw [hId, List.map_id]
      unfold BitVec.fromBEBytes BitVec.toBEBytes
      rw [BitVec.toNat_cast, List.reverse_reverse,
        BitVec.fromLEBytes_toLEBytes (show 32 % 8 = 0 by decide), BitVec.toNat_cast]
    have hbv := BitVec.eq_of_toNat_eq he
    exact u32_bv_injective hbv
  rw [hdecode _ _ hd, hdecode _ _ hs]

/-- Exact output bytes for each party's local XOR. -/
theorem xor_regs_encoded (a b : mpc_ref.Share) :
    ∃ out : mpc_ref.Share, mpc_ref.rv32.xor_regs a b = ok out ∧
      out.device.val = List.replicate 28 (0#u8) ++
        lowBytes (RegisterLogic.lowWord a.device ^^^ RegisterLogic.lowWord b.device) ∧
      out.server.val = List.replicate 28 (0#u8) ++
        lowBytes (RegisterLogic.lowWord a.server ^^^ RegisterLogic.lowWord b.server) := by
  rw [RegisterLogic.xor_regs_local]
  exact from_u32_shares_correct _ _

/-- The extracted register XOR reconstructs the XOR of the opened inputs. -/
theorem xor_regs_open (a b : mpc_ref.Share) :
    ∃ (out : mpc_ref.Share) (av bv : U32),
      mpc_ref.rv32.clear_u32 a = ok av ∧ mpc_ref.rv32.clear_u32 b = ok bv ∧
      mpc_ref.rv32.xor_regs a b = ok out ∧ mpc_ref.rv32.clear_u32 out = ok (av ^^^ bv) := by
  open RegisterLogic in
  obtain ⟨out, he, ho⟩ := from_u32_shares_open (lowWord a.device ^^^ lowWord b.device)
    (lowWord a.server ^^^ lowWord b.server)
  open RegisterLogic in
  refine ⟨out, lowWord a.device ^^^ lowWord a.server, lowWord b.device ^^^ lowWord b.server,
    clear_u32_correct a, clear_u32_correct b, (xor_regs_local a b).trans he, ?_⟩
  rw [ho]
  congr 1
  apply u32_bv_injective
  simp only [UScalar.bv_xor]
  ac_rfl

open RegisterLogic in
/-- XORI masks only one party's word with the public immediate. -/
theorem xor_imm_open (s : mpc_ref.Share) (imm : U32) :
    ∃ (out : mpc_ref.Share) (x : U32), mpc_ref.rv32.clear_u32 s = ok x ∧
      mpc_ref.rv32.xor_imm s imm = ok out ∧ mpc_ref.rv32.clear_u32 out = ok (x ^^^ imm) := by
  let d := lowWord s.device
  let v := lowWord s.server
  obtain ⟨out, he, ho⟩ := from_u32_shares_open (d ^^^ imm) v
  refine ⟨out, d ^^^ v, clear_u32_correct s, ?_, ?_⟩
  · simpa [mpc_ref.rv32.xor_imm, low32_pair_correct, lift, d, v] using he
  · rw [ho]
    congr 1
    apply u32_bv_injective
    simp only [UScalar.bv_xor]
    ac_rfl

open RegisterLogic in
/-- ANDI distributes over the two XOR shares. -/
theorem and_imm_open (s : mpc_ref.Share) (imm : U32) :
    ∃ (out : mpc_ref.Share) (x : U32), mpc_ref.rv32.clear_u32 s = ok x ∧
      mpc_ref.rv32.and_imm s imm = ok out ∧ mpc_ref.rv32.clear_u32 out = ok (x &&& imm) := by
  let d := lowWord s.device
  let v := lowWord s.server
  obtain ⟨out, he, ho⟩ := from_u32_shares_open (d &&& imm) (v &&& imm)
  refine ⟨out, d ^^^ v, clear_u32_correct s, ?_, ?_⟩
  · simpa [mpc_ref.rv32.and_imm, low32_pair_correct, lift, d, v] using he
  · rw [ho]
    congr 1
    apply u32_bv_injective
    simp only [UScalar.bv_xor, UScalar.bv_and]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases d.bv.getLsbD i <;> cases v.bv.getLsbD i <;> cases imm.bv.getLsbD i <;> decide

open RegisterLogic in
/-- ORI reconstructs `x OR imm` using the public-mask identity. -/
theorem or_imm_open (s : mpc_ref.Share) (imm : U32) :
    ∃ (out : mpc_ref.Share) (x : U32), mpc_ref.rv32.clear_u32 s = ok x ∧
      mpc_ref.rv32.or_imm s imm = ok out ∧ mpc_ref.rv32.clear_u32 out = ok (x ||| imm) := by
  let d := lowWord s.device
  let v := lowWord s.server
  obtain ⟨out, he, ho⟩ := from_u32_shares_open (d ^^^ imm ^^^ (d &&& imm)) (v ^^^ (v &&& imm))
  refine ⟨out, d ^^^ v, clear_u32_correct s, ?_, ?_⟩
  · simpa [mpc_ref.rv32.or_imm, low32_pair_correct, lift, d, v] using he
  · rw [ho]
    congr 1
    apply u32_bv_injective
    simp only [UScalar.bv_xor, UScalar.bv_and, UScalar.bv_or]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases d.bv.getLsbD i <;> cases v.bv.getLsbD i <;> cases imm.bv.getLsbD i <;> decide

end MpcRef.ShareEncoding
