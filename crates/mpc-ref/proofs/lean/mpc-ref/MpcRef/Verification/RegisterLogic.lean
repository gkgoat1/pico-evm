module

public import MpcRef.Extraction
public import MpcRef.Verification.Algebra

@[expose] public section
open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM

namespace MpcRef.RegisterLogic

/-- Interpret the low four bytes in the guest's big-endian share layout. -/
def lowWord (bytes : Aeneas.Std.Array U8 32#usize) : U32 :=
  Aeneas.Std.core.num.U32.from_be_bytes
    (Aeneas.Std.Array.make 4#usize [bytes.val[28]!, bytes.val[29]!, bytes.val[30]!, bytes.val[31]!])

theorem low32_pair_correct (s : mpc_ref.Share) :
    mpc_ref.rv32.low32_pair s = ok (lowWord s.device, lowWord s.server) := by
  simp [mpc_ref.rv32.low32_pair, lowWord, Aeneas.Std.Array.index_usize,
    core.num.U32.from_be_bytes, rust_primitives.arithmetic.from_be_bytes_u32]

/-- The extracted read of one register succeeds and reconstructs its RV32 word. -/
theorem clear_u32_correct (s : mpc_ref.Share) :
    mpc_ref.rv32.clear_u32 s = ok (lowWord s.device ^^^ lowWord s.server) := by
  simp [mpc_ref.rv32.clear_u32, low32_pair_correct]

/-- The extracted XOR computes each output share locally from its two input words. -/
theorem xor_regs_local (a b : mpc_ref.Share) :
    mpc_ref.rv32.xor_regs a b =
      mpc_ref.rv32.from_u32_shares (lowWord a.device ^^^ lowWord b.device)
        (lowWord a.server ^^^ lowWord b.server) := by
  simp [mpc_ref.rv32.xor_regs, low32_pair_correct, lift]

end MpcRef.RegisterLogic
