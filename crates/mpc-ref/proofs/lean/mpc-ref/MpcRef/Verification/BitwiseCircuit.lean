module

public import MpcRef.Verification.Algebra

@[expose] public section

namespace MpcRef.BitwiseCircuit

abbrev Shared (w : Nat) := BitVec w × BitVec w

def reveal (x : Shared w) : BitVec w := x.1 ^^^ x.2

def xorShares (x y : Shared w) : Shared w := (x.1 ^^^ y.1, x.2 ^^^ y.2)

theorem reveal_xor (x y : Shared w) : reveal (xorShares x y) = reveal x ^^^ reveal y := by
  change (x.1 ^^^ y.1) ^^^ (x.2 ^^^ y.2) = (x.1 ^^^ x.2) ^^^ (y.1 ^^^ y.2)
  rw [BitVec.xor_assoc, BitVec.xor_assoc, ← BitVec.xor_assoc y.1, BitVec.xor_comm y.1 x.2,
    BitVec.xor_assoc x.2]

/-- Only the reconstruction equation is needed for correctness. Freshness
and sampling are separate hypotheses for privacy. -/
structure Triple (w : Nat) where
  a : Shared w
  b : Shared w
  c : Shared w
  valid : reveal c = reveal a &&& reveal b

def andShares (x y : Shared w) (t : Triple w) : Shared w :=
  let e := reveal x ^^^ reveal t.a
  let f := reveal y ^^^ reveal t.b
  (Algebra.beaver_share t.c.1 t.a.1 t.b.1 e f true,
   Algebra.beaver_share t.c.2 t.a.2 t.b.2 e f false)

theorem reveal_and (x y : Shared w) (t : Triple w) :
    reveal (andShares x y t) = reveal x &&& reveal y := by
  simpa only [reveal, andShares, Algebra.open2] using
    Algebra.beaver_open x.1 x.2 y.1 y.2 t.a.1 t.a.2 t.b.1 t.b.2 t.c.1 t.c.2 t.valid

/-- Straight-line word expressions over input wires. The expression shape
and thus the number and order of triple requests are public. -/
inductive Expr (inputs : Nat) where
  | input (i : Fin inputs)
  | xor (a b : Expr inputs)
  | band (a b : Expr inputs)

def Expr.cost : Expr inputs → Nat
  | .input _ => 0
  | .xor a b => a.cost + b.cost
  | .band a b => a.cost + b.cost + 1

def Expr.clear (env : Fin inputs → BitVec w) : Expr inputs → BitVec w
  | .input i => env i
  | .xor a b => a.clear env ^^^ b.clear env
  | .band a b => a.clear env &&& b.clear env

/-- Evaluation returns the unused suffix of the triple pool. It fails if the
pool is too short; the caller must provide independent triples for privacy. -/
def Expr.shared (env : Fin inputs → Shared w) :
    Expr inputs → List (Triple w) → Option (Shared w × List (Triple w))
  | .input i, ts => some (env i, ts)
  | .xor a b, ts => do
    let (x, ts) ← a.shared env ts
    let (y, ts) ← b.shared env ts
    pure (xorShares x y, ts)
  | .band a b, ts => do
    let (x, ts) ← a.shared env ts
    let (y, ts) ← b.shared env ts
    match ts with
    | [] => none
    | t :: tail => some (andShares x y t, tail)

/-- With enough valid triples, the result reconstructs the clear execution
and consumes exactly the prescribed prefix. Each AND draws a different pool
position. This theorem does not assert that the pool's entries are fresh. -/
theorem Expr.shared_correct (env : Fin inputs → Shared w) (expr : Expr inputs)
    (ts : List (Triple w)) (h : expr.cost ≤ ts.length) :
    ∃ out, expr.shared env ts = some (out, ts.drop expr.cost) ∧
      reveal out = expr.clear (fun i => reveal (env i)) := by
  induction expr generalizing ts with
  | input i => exact ⟨env i, rfl, rfl⟩
  | xor a b ha hb =>
    have hc : a.cost + b.cost ≤ ts.length := h
    obtain ⟨x, hx, hx'⟩ := ha ts (by omega)
    obtain ⟨y, hy, hy'⟩ := hb (ts.drop a.cost) (by simp; omega)
    refine ⟨xorShares x y, ?_, ?_⟩
    · simp [Expr.shared, hx, hy, Expr.cost, List.drop_drop]
    · simp [Expr.clear, reveal_xor, hx', hy']
  | band a b ha hb =>
    have hc : a.cost + b.cost + 1 ≤ ts.length := h
    obtain ⟨x, hx, hx'⟩ := ha ts (by omega)
    obtain ⟨y, hy, hy'⟩ := hb (ts.drop a.cost) (by simp; omega)
    have hn : ((ts.drop a.cost).drop b.cost).length ≠ 0 := by simp; omega
    cases hs : (ts.drop a.cost).drop b.cost with
    | nil => simp [hs] at hn
    | cons t tail =>
      have htail := congrArg (List.drop 1) hs
      simp [List.drop_drop, Nat.add_comm] at htail
      refine ⟨andShares x y t, ?_, ?_⟩
      · simp [Expr.shared, hx, hy, hs, Expr.cost]
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using htail.symm
      · simp [Expr.clear, reveal_and, hx', hy']

end MpcRef.BitwiseCircuit
