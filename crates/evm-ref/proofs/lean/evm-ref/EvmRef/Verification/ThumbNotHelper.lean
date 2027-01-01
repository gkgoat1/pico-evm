module

public import EvmRef.Verification.ThumbNotLoop
public import EvmRef.Verification.ThumbByteLoop
public import EvmRef.Verification.ThumbReturn

/-!
# The native `evm_u256_not` helper contract

`evm_u256_not` complements the 32-byte source word in place or into a
disjoint destination word. Prologue/epilogue register saves and the `bx lr`
return are separate; this module states the byte-memory effect contract the
opcode handlers consume, mirroring `ThumbPushWord`.
-/

@[expose] public section

namespace PicoEvm.ThumbNotHelper

open ThumbReturn (Word aligned)
open ThumbByteLoop (Memory)
open ThumbNotLoop (notLoop not_at)

/-- The helper's byte-memory effect: complement exactly 32 bytes from `src`
into `dst`. -/
def notWord (mem : Memory) (dst src : Word) : Memory :=
  notLoop mem dst.toNat src.toNat 32

/-- Inside the destination word every byte is complemented; outside nothing
changes. -/
theorem notWord_at (mem : Memory) (dst src : Word) (i : Nat)
    (hsep : dst.toNat + 32 ≤ src.toNat ∨ src.toNat + 32 ≤ dst.toNat ∨ dst.toNat = src.toNat) :
    notWord mem dst src i =
      if dst.toNat ≤ i ∧ i < dst.toNat + 32 then 255 - mem (src.toNat + (i - dst.toNat)) else mem i :=
  not_at mem dst.toNat src.toNat 32 i hsep
