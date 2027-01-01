import MpcRef.Extraction

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM

namespace MpcRef.ByteRange

abbrev Range := core.ops.range.Range Usize
abbrev next := core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
  core.Usize.Insts.CoreIterRangeStep

/-- At or beyond the exclusive end, the iterator returns without updating its cursor. -/
theorem next_done (r : Range) (h : r.«end».val ≤ r.start.val) :
    next r = ok (none, r) := by
  have hc : compare r.start.val r.«end».val ≠ .lt := fun he =>
    Nat.not_lt_of_ge h (Nat.compare_eq_lt.mp he)
  cases he : compare r.start.val r.«end».val with
  | lt => exact (hc he).elim
  | eq => simp [core.IteratorRange.next, core.Usize.Insts.CoreCmpPartialOrdUsize, core.mkUPartialOrd, he]
  | gt => simp [core.IteratorRange.next, core.Usize.Insts.CoreCmpPartialOrdUsize, core.mkUPartialOrd, he]

/-- Before the exclusive end, the iterator yields the old cursor and advances by one. -/
theorem next_succ (r : Range) (h : r.start.val < r.«end».val) :
    ∃ j : Usize, j.val = r.start.val + 1 ∧ next r = ok (some r.start, {r with start := j}) := by
  have hc := Nat.compare_eq_lt.mpr h
  have hbound : ¬ r.start.val + (1#usize).val > UScalar.max .Usize := by
    rw [UScalar.max]
    have he := r.«end».hmax
    have h1 : (1#usize).val = 1 := by scalar_tac
    rw [h1]
    omega
  let z := UScalar.overflowing_add r.start 1#usize
  obtain ⟨hz, hf⟩ := (ite_eq_right hbound ▸ UScalar.overflowing_add_eq r.start 1#usize)
  refine ⟨z.1, by simpa [z] using hz, ?_⟩
  simp [core.IteratorRange.next, core.Usize.Insts.CoreCmpPartialOrdUsize, core.mkUPartialOrd, hc,
    core.Usize.Insts.CoreCloneClone.clone, core.Usize.Insts.CoreIterRangeStep.forward_checked,
    core.convert.TryFromUTInfallible.Blanket.try_from, core.convert.From.Blanket.from,
    core.num.Usize.checked_add, core.num.Usize.overflowing_add,
    rust_primitives.arithmetic.overflowing_add_usize]
  cases hz' : UScalar.overflowing_add r.start 1#usize with
  | mk k flag =>
    rw [hz'] at hf
    cases flag <;> simp_all [z]

end MpcRef.ByteRange
