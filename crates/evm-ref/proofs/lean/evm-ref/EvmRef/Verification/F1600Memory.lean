import EvmRef.Verification.F1600Reference

/-! Pointwise memory-write lemmas used by the F1600 model agreement proof. -/

open Aeneas CoreModels
open Aeneas.Std hiding namespace core alloc
open RustM
open evm_ref

namespace PicoEvm.F1600Memory

theorem arrayGetD_setIfInBounds_of_lt (a : Array UInt8) (j : Nat) (b : UInt8) (i : Nat)
    (hj : j < a.size) :
    (a.setIfInBounds j b).getD i 0 = if i = j then b else a.getD i 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
    ← Array.getElem?_toList, ← Array.getElem?_toList, Array.toList_setIfInBounds]
  by_cases hij : i = j
  · subst i
    have hj' : j < a.toList.length := by simpa using hj
    rw [List.getElem?_set_self hj']
    simp
  · rw [List.getElem?_set_ne (i := j) (j := i) (Ne.symm hij)]
    simp [hij]

theorem fold_range_size_array (n : Nat) (data : Array UInt8) (start : Nat)
    (f : Nat → UInt8) :
    ((List.range n).foldl (fun d j => d.setIfInBounds (start + j) (f j)) data).size =
      data.size := by
  induction n generalizing data with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [Array.size_setIfInBounds]
    exact ih data

theorem fold_range_getD_array (n : Nat) (data : Array UInt8) (start : Nat)
    (f : Nat → UInt8) (i : Nat) (hdata : ∀ j, j < n → start + j < data.size) :
    ((List.range n).foldl (fun d j => d.setIfInBounds (start + j) (f j)) data).getD i 0 =
      if start ≤ i ∧ i < start + n then f (i - start) else data.getD i 0 := by
  induction n generalizing data with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hlast : start + n <
        ((List.range n).foldl (fun d j => d.setIfInBounds (start + j) (f j)) data).size := by
      rw [fold_range_size_array]
      exact hdata n (by omega)
    rw [arrayGetD_setIfInBounds_of_lt _ _ _ _ hlast]
    by_cases hi : i = start + n
    · subst i
      rw [ite_eq_left rfl]
      have hout : start ≤ start + n ∧ start + n < start + (n + 1) := by omega
      rw [ite_eq_left hout, show start + n - start = n by omega]
    · rw [ite_eq_right hi]
      by_cases earlier : start ≤ i ∧ i < start + n
      · have hout : start ≤ i ∧ i < start + (n + 1) := by omega
        rw [ite_eq_left hout]
        rw [ih data (fun j hj => hdata j (by omega)), ite_eq_left earlier]
      · have hout : ¬ (start ≤ i ∧ i < start + (n + 1)) := by omega
        rw [ite_eq_right hout]
        rw [ih data (fun j hj => hdata j (by omega)), ite_eq_right earlier]

theorem listGetD_set_of_lt {α : Type} (data : List α) (j : Nat) (b : α) (i : Nat)
    (default : α) (hj : j < data.length) :
    (data.set j b).getD i default = if i = j then b else data.getD i default := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases hij : i = j
  · subst i
    rw [List.getElem?_set_self hj]
    simp
  · rw [List.getElem?_set_ne (i := j) (j := i) (Ne.symm hij)]
    simp [hij]

theorem fold_range_length_list {α : Type} (n : Nat) (data : List α) (start : Nat)
    (f : Nat → α) :
    ((List.range n).foldl (fun d j => d.set (start + j) (f j)) data).length =
      data.length := by
  induction n generalizing data with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [List.length_set]
    exact ih data

theorem fold_range_getD_list {α : Type} (n : Nat) (data : List α) (start : Nat)
    (f : Nat → α) (i : Nat) (default : α)
    (hdata : ∀ j, j < n → start + j < data.length) :
    ((List.range n).foldl (fun d j => d.set (start + j) (f j)) data).getD i default =
      if start ≤ i ∧ i < start + n then f (i - start) else data.getD i default := by
  induction n generalizing data with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hlast : start + n <
        ((List.range n).foldl (fun d j => d.set (start + j) (f j)) data).length := by
      rw [fold_range_length_list]
      exact hdata n (by omega)
    rw [listGetD_set_of_lt _ _ _ _ _ hlast]
    by_cases hi : i = start + n
    · subst i
      rw [ite_eq_left rfl]
      have hout : start ≤ start + n ∧ start + n < start + (n + 1) := by omega
      rw [ite_eq_left hout, show start + n - start = n by omega]
    · rw [ite_eq_right hi]
      by_cases earlier : start ≤ i ∧ i < start + n
      · have hout : start ≤ i ∧ i < start + (n + 1) := by omega
        rw [ite_eq_left hout]
        rw [ih data (fun j hj => hdata j (by omega)), ite_eq_left earlier]
      · have hout : ¬ (start ≤ i ∧ i < start + (n + 1)) := by omega
        rw [ite_eq_right hout]
        rw [ih data (fun j hj => hdata j (by omega)), ite_eq_right earlier]

theorem writeData_getD (data : Array UInt8) (stop i : Nat) :
    (if data.size < stop then data ++ Array.replicate (stop - data.size) 0 else data).getD i 0 =
      data.getD i 0 := by
  by_cases h : data.size < stop
  · rw [ite_eq_left h]
    by_cases hi : i < data.size
    · rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
        Array.getElem?_append, ite_eq_left hi]
    · have hge : data.size ≤ i := by omega
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
        Array.getElem?_append, ite_eq_right hi, Array.getElem?_replicate,
        Array.getElem?_eq_none hge]
      split <;> simp
  · rw [ite_eq_right h]

theorem memoryWrite_getD (m : EvmSpec.Memory) (start : Nat) (bytes : Array UInt8) (i : Nat) :
    (m.write start bytes).data.getD i 0 =
      if start ≤ i ∧ i < start + bytes.size then bytes.getD (i - start) 0
      else m.data.getD i 0 := by
  by_cases h : bytes.size = 0
  · simp [EvmSpec.Memory.write, h]
  · rw [EvmSpec.Memory.write, ite_eq_right h]
    dsimp only
    have hdata : ∀ j, j < bytes.size → start + j <
        (if m.data.size < start + bytes.size then
          m.data ++ Array.replicate (start + bytes.size - m.data.size) 0 else m.data).size := by
      intro j hj
      by_cases he : m.data.size < start + bytes.size
      · rw [ite_eq_left he, Array.size_append, Array.size_replicate]
        omega
      · rw [ite_eq_right he]
        have hge : start + bytes.size ≤ m.data.size := by omega
        omega
    rw [fold_range_getD_array bytes.size _ start (fun j => bytes.getD j 0) i hdata]
    by_cases hi : start ≤ i ∧ i < start + bytes.size
    · simp only [ite_eq_left hi]
    · simp only [ite_eq_right hi, writeData_getD]

theorem writeFrom_getD (offset : Nat) (permuted mem : List U8) (i : Nat)
    (hbound : offset + 200 ≤ mem.length) :
    (PicoEvm.F1600Reference.writeFrom offset permuted 0 mem).getD i 0#u8 =
      if offset ≤ i ∧ i < offset + 200 then permuted.getD (i - offset) 0#u8
      else mem.getD i 0#u8 := by
  rw [PicoEvm.F1600Reference.writeFrom_zero]
  refine fold_range_getD_list 200 mem offset (fun j => permuted.getD j 0#u8) i 0#u8 ?_
  intro j hj
  omega

/-- Convert the extracted fixed byte array to the model's dynamic byte array. -/
def hostBytes (a : Array U8 200#usize) : Array UInt8 :=
  a.val.toArray.map (fun b => UInt8.ofNat b.val)

theorem hostBytes_size (a : Array U8 200#usize) : (hostBytes a).size = 200 := by
  simp [hostBytes, a.property]

theorem hostBytes_getD (a : Array U8 200#usize) (i : Nat) (hi : i < 200) :
    (hostBytes a).getD i 0 = UInt8.ofNat (a.val.getD i 0#u8).val := by
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  have hi' : i < a.val.length := by simpa using hi
  simp [hostBytes, List.getElem?_toArray, List.getElem?_eq_getElem hi']

theorem writeFrom_length (offset : Nat) (permuted mem : List U8) :
    (PicoEvm.F1600Reference.writeFrom offset permuted 0 mem).length = mem.length := by
  rw [PicoEvm.F1600Reference.writeFrom_zero]
  exact fold_range_length_list 200 mem offset (fun j => permuted.getD j 0#u8)

theorem memoryWrite_data_size_le (m : EvmSpec.Memory) (start : Nat) (bytes : Array UInt8)
    (hdata : m.data.size ≤ m.size) (hbound : start + bytes.size ≤ m.size) :
    (m.write start bytes).data.size ≤ m.size := by
  by_cases h : bytes.size = 0
  · simp [EvmSpec.Memory.write, h, hdata]
  · rw [EvmSpec.Memory.write, ite_eq_right h]
    dsimp only
    rw [fold_range_size_array]
    by_cases he : m.data.size < start + bytes.size
    · rw [ite_eq_left he, Array.size_append, Array.size_replicate]
      omega
    · rw [ite_eq_right he]
      exact hdata

theorem arrayGetD_eq_zero_of_le (a : Array UInt8) (i : Nat) (h : a.size ≤ i) :
    a.getD i 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]
  rfl

theorem listGetD_resize_of_lt (l : List U8) (n i : Nat) (hi : i < l.length) (hin : i < n) :
    (l.resize n 0#u8).getD i 0#u8 = l.getD i 0#u8 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  simp [List.resize, List.getElem?_append, hi, hin]

theorem listGetD_resize_of_ge (l : List U8) (n i : Nat) (hi : l.length ≤ i) (hin : i < n) :
    (l.resize n 0#u8).getD i 0#u8 = 0#u8 := by
  rw [List.getD_eq_getElem?_getD]
  simp [List.resize, List.getElem?_append, hi, hin]
  have hmin : min n l.length = l.length := by omega
  rw [ite_eq_right (by omega : ¬ i < l.length), hmin, List.getElem?_replicate]
  split <;> simp

end PicoEvm.F1600Memory
