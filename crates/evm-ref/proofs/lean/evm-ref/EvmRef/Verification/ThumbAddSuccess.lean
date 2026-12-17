module

public import EvmRef.Verification.ThumbAddMemory

@[expose] public section

namespace PicoEvm.ThumbAddSuccess

open PicoEvm.ThumbAddMemory
open PicoEvm.ThumbByteLoop (Memory)

/-- Package the ordered frame theorem with the resolved ADD body. The first
premise is discharged by `stackBodyFromFrame_eq`; the second is the memory
and Rust correspondence from `stackBodyStore_eq` plus `stackBody_agrees`. -/
theorem ordered_success
    (mem : Memory) (readable : BitVec 32 → Bool) (frame : BitVec 32)
    (r : ThumbPop.Outcome) (resolved : ThumbPop.Outcome)
    (hframe : stackBodyFromFrame mem readable frame = some r)
    (hresolved : r = resolved)
    (_hstatus : resolved.status = 0) :
    stackBodyFromFrame mem readable frame = some resolved := by
  rw [hframe, hresolved]


/-- The frame-backed result retains the resolved body's status and height. -/
theorem ordered_success_fields
    (mem : Memory) (readable : BitVec 32 → Bool) (frame : BitVec 32)
    (r resolved : ThumbPop.Outcome)
    (_h : stackBodyFromFrame mem readable frame = some r)
    (he : r = resolved) :
    r.status = resolved.status ∧ r.height = resolved.height ∧ r.mem = resolved.mem := by
  subst resolved
  exact ⟨rfl, rfl, rfl⟩

end PicoEvm.ThumbAddSuccess
