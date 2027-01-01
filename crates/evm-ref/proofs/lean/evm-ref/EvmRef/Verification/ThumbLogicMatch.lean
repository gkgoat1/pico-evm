import EvmRef.Verification.ThumbLogicHelper
import EvmRef.Verification.ThumbPop

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM

namespace PicoEvm.ThumbLogicMatch

open PicoEvm.AddReference
open PicoEvm.ThumbReturn (Word)

/-- The word the logic helper leaves in the destination: bytewise application
of `op` to the two operand words. -/
def logicWordWord (op : BitVec 8 → BitVec 8 → BitVec 8)
    (a b : WordBytes) : WordBytes :=
  Aeneas.Std.Array.from
    (List.ofFn fun i : Fin 32 =>
      Aeneas.Std.U8.ofNat
        (op (a.val[i.val]'(by simp)).bv (b.val[i.val]'(by simp)).bv).toNat
        (by have h := (op (a.val[i.val]'(by simp)).bv (b.val[i.val]'(by simp)).bv).isLt; show _ ≤ 255; omega))
    (by simp)

/-- A byte of `logicWordWord` is the `op` of the operand bytes. -/
theorem logicWordWord_byte (op : BitVec 8 → BitVec 8 → BitVec 8)
    (a b : WordBytes) (j : Fin 32) :
    ((logicWordWord op a b).val[j.val]'(by simp)).bv =
      op (a.val[j.val]'(by simp)).bv (b.val[j.val]'(by simp)).bv := by
  have hval : (logicWordWord op a b).val[j.val]'(by simp) =
      Aeneas.Std.U8.ofNat
        (op (a.val[j.val]'(by simp)).bv (b.val[j.val]'(by simp)).bv).toNat
        (by have h := (op (a.val[j.val]'(by simp)).bv (b.val[j.val]'(by simp)).bv).isLt; show _ ≤ 255; omega) := by
    have hl : (logicWordWord op a b).val =
        List.ofFn (fun i : Fin 32 =>
          Aeneas.Std.U8.ofNat
            (op (a.val[i.val]'(by simp)).bv (b.val[i.val]'(by simp)).bv).toNat
            (by have h := (op (a.val[i.val]'(by simp)).bv (b.val[i.val]'(by simp)).bv).isLt; show _ ≤ 255; omega)) :=
      Aeneas.Std.Array.from_val _ _
    have hq := congrArg (fun l : List Aeneas.Std.U8 => l[j.val]?) hl
    rw [List.getElem?_eq_getElem (by simp : j.val < (logicWordWord op a b).val.length),
        List.getElem?_eq_getElem (by simp : j.val < (List.ofFn (fun i : Fin 32 =>
          Aeneas.Std.U8.ofNat
            (op (a.val[i.val]'(by simp)).bv (b.val[i.val]'(by simp)).bv).toNat
            (by have h := (op (a.val[i.val]'(by simp)).bv (b.val[i.val]'(by simp)).bv).isLt; show _ ≤ 255; omega))).length)] at hq
    rw [List.getElem_ofFn] at hq
    exact Option.some.inj hq
  rw [hval]
  simp only [Aeneas.Std.U8.ofNat_bv]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]

/-- The in-place logic helper turns the first operand word into the `op` of the
two operand words. -/
theorem wordMatch_logic (op : BitVec 8 → BitVec 8 → BitVec 8)
    (mem : PicoEvm.ThumbByteLoop.Memory) (scratchW : Word)
    (top1 top2 : WordBytes)
    (hs2 : (scratchW + 32).toNat = scratchW.toNat + 32)
    (h1 : PicoEvm.ThumbPop.WordMatch mem scratchW.toNat top1)
    (h2 : PicoEvm.ThumbPop.WordMatch mem (scratchW.toNat + 32) top2) :
    PicoEvm.ThumbPop.WordMatch
      (PicoEvm.ThumbLogicHelper.logicWord op mem scratchW scratchW (scratchW + 32))
      scratchW.toNat (logicWordWord op top1 top2) := by
  intro j
  have hside : (PicoEvm.ThumbLogicHelper.logicWord op mem scratchW scratchW (scratchW + 32))
      (scratchW.toNat + j.val) =
      op (mem (scratchW.toNat + j.val)) (mem (scratchW.toNat + 32 + j.val)) := by
    rw [PicoEvm.ThumbLogicHelper.logicWord_at op mem scratchW scratchW (scratchW + 32)
      (scratchW.toNat + j.val) (Or.inr (Or.inr rfl)) (Or.inl (by omega))]
    rw [ite_eq_left ⟨by omega, by omega⟩]
    have h1' : scratchW.toNat + (scratchW.toNat + j.val - scratchW.toNat) = scratchW.toNat + j.val := by omega
    have h2' : (scratchW + 32).toNat + (scratchW.toNat + j.val - scratchW.toNat) = scratchW.toNat + 32 + j.val := by
      omega
    rw [h1', h2']
  rw [hside]
  have hb := logicWordWord_byte op top1 top2 j
  rw [show (scratchW.toNat + j.val) = scratchW.toNat + j.val from rfl]
  rw [h1 j, show scratchW.toNat + 32 + j.val = (scratchW.toNat + 32) + j.val from by omega]
  rw [h2 j]
  exact hb.symm

end PicoEvm.ThumbLogicMatch
