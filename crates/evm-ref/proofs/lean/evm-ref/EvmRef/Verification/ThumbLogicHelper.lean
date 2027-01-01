import EvmRef.Verification.ThumbLogicLoop
import EvmRef.Verification.ThumbByteLoop
import EvmRef.Verification.ThumbReturn
import EvmRef.Verification.ThumbF1600Handler

/-!
# The native `evm_u256_and` / `or` / `xor` helper contracts

`LOGIC op` transforms 32 bytes from the two source words into `dst`. This
module states the byte-memory effect contract the opcode handlers consume.
-/

namespace PicoEvm.ThumbLogicHelper

open PicoEvm.ThumbReturn (Word aligned)
open PicoEvm.ThumbByteLoop (Memory)

/-- The helper's byte-memory effect: transform 32 bytes of `src1`/`src2`
into `dst` with `op`. -/
def logicWord (op : BitVec 8 → BitVec 8 → BitVec 8) (mem : Memory)
    (dst src1 src2 : Word) : Memory :=
  PicoEvm.ThumbLogicLoop.logicLoop op mem dst.toNat src1.toNat src2.toNat 32

/-- Inside the destination word every byte is the bytewise `op` of the sources;
outside nothing changes. -/
theorem logicWord_at (op : BitVec 8 → BitVec 8 → BitVec 8) (mem : Memory)
    (dst src1 src2 : Word) (i : Nat)
    (hsep1 : dst.toNat + 32 ≤ src1.toNat ∨ src1.toNat + 32 ≤ dst.toNat ∨ dst.toNat = src1.toNat)
    (hsep2 : dst.toNat + 32 ≤ src2.toNat ∨ src2.toNat + 32 ≤ dst.toNat ∨ dst.toNat = src2.toNat) :
    logicWord op mem dst src1 src2 i =
      if dst.toNat ≤ i ∧ i < dst.toNat + 32 then
        op (mem (src1.toNat + (i - dst.toNat))) (mem (src2.toNat + (i - dst.toNat)))
      else mem i :=
  PicoEvm.ThumbLogicLoop.logic_at op mem dst.toNat src1.toNat src2.toNat 32 i hsep1 hsep2

/-- The loop leaves everything outside the destination word alone. -/
theorem logicStage (op : BitVec 8 → BitVec 8 → BitVec 8) (mem : Memory)
    (dst src1 src2 : Word) (i : Nat)
    (hsep1 : dst.toNat + 32 ≤ src1.toNat ∨ src1.toNat + 32 ≤ dst.toNat ∨ dst.toNat = src1.toNat)
    (hsep2 : dst.toNat + 32 ≤ src2.toNat ∨ src2.toNat + 32 ≤ dst.toNat ∨ dst.toNat = src2.toNat)
    (hout : ¬ (dst.toNat ≤ i ∧ i < dst.toNat + 32)) :
    logicWord op mem dst src1 src2 i = mem i := by
  rw [logicWord_at op mem dst src1 src2 i hsep1 hsep2]
  exact ite_eq_right hout

/-- `evm_u256_and`: bytewise `and`. -/
def andWord (mem : Memory) (dst src1 src2 : Word) : Memory :=
  logicWord (fun a b => a &&& b) mem dst src1 src2

/-- `evm_u256_or`: bytewise `or`. -/
def orWord (mem : Memory) (dst src1 src2 : Word) : Memory :=
  logicWord (fun a b => a ||| b) mem dst src1 src2

/-- `evm_u256_xor`: bytewise `xor`. -/
def xorWord (mem : Memory) (dst src1 src2 : Word) : Memory :=
  logicWord (fun a b => a ^^^ b) mem dst src1 src2

end PicoEvm.ThumbLogicHelper
