import EvmRef.Verification.ThumbIszeroWord
import EvmRef.Verification.ThumbIszeroHelper

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM

namespace PicoEvm.ThumbIszeroMatch

open PicoEvm.AddReference
open PicoEvm.ThumbReturn (Word)

theorem wordMatch_iszero (mem : PicoEvm.ThumbByteLoop.Memory) (scratchW : Word)
    (top : PicoEvm.AddReference.WordBytes)
    (h : PicoEvm.ThumbPop.WordMatch mem scratchW.toNat top) :
    PicoEvm.ThumbPop.WordMatch
      (PicoEvm.ThumbIszeroHelper.iszeroWord mem scratchW.toNat scratchW.toNat)
      scratchW.toNat (PicoEvm.ThumbIszeroWord.iszeroWordWord top) := by
  intro j
  have hbyte := PicoEvm.ThumbIszeroWord.iszeroWord_bytes mem scratchW.toNat scratchW.toNat top h j
  rw [hbyte]
  have hval : (PicoEvm.ThumbIszeroWord.iszeroWordWord top).val[j.val]'(by simp) =
      (if j.val = 31 ∧ PicoEvm.AddReference.decode top = 0 then (1#u8) else (0#u8)) := by
    have hl : (PicoEvm.ThumbIszeroWord.iszeroWordWord top).val =
        List.ofFn (fun i : Fin 32 =>
          if i.val = 31 ∧ PicoEvm.AddReference.decode top = 0 then (1#u8) else (0#u8)) :=
      Aeneas.Std.Array.from_val _ _
    have hq := congrArg (fun l : List Aeneas.Std.U8 => l[j.val]?) hl
    rw [List.getElem?_eq_getElem (by simp : j.val < (PicoEvm.ThumbIszeroWord.iszeroWordWord top).val.length),
        List.getElem?_eq_getElem (by simp : j.val < (List.ofFn (fun i : Fin 32 =>
          if i.val = 31 ∧ PicoEvm.AddReference.decode top = 0 then (1#u8) else (0#u8))).length)] at hq
    simp only [List.getElem_ofFn] at hq
    exact Option.some.inj hq
  rw [hval]
  by_cases hc : j.val = 31 ∧ PicoEvm.AddReference.decode top = 0
  · rw [if_pos hc, if_pos hc]
    rfl
  · rw [if_neg hc, if_neg hc]
    rfl

end PicoEvm.ThumbIszeroMatch
