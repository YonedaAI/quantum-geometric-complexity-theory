module

public import QGCT.Gap.TupleSquareMarginal

/-!
# Ordinary and discounted insertions below threshold
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Square

open Terminal renaming count → tally

variable {E H U V W : Pool n} {x y z : BooleanFunction n} {r a c : ℕ}
  {o : Op} {v : Fin (signature.Arity o) → BooleanFunction n}

variable {f : Code n → BooleanFunction n}


theorem admits (x : BooleanFunction n) (hu : tally H U < r) :
    tally H (insert x U) ≤ r := (Terminal.grow H U x).trans hu

theorem waive (hd : Disjoint E H) (hf : Certifies E H f)
    (hv : ∀ i, v i ∈ U) (hx : applyGate o v ∈ E) (hu : tally H U < r) :
    raw E H f r (insert (applyGate o v) U) ≤ raw E H f r U := by
  by_cases hn : applyGate o v ∈ U
  · rw [Set.insert_eq_of_mem hn]
  have hs := Terminal.stable (Set.disjoint_left.mp hd hx) U
  have hi := raw_eq E f (admits (applyGate o v) hu)
  rw [hs] at hi
  have := raw_eq E f hu.le
  have := Terminal.grow E U (applyGate o v)
  have := gain hf hv hx hn
  omega

theorem step (hd : Disjoint E H) (hf : Certifies E H f)
    (hv : ∀ i, v i ∈ U) (hu : tally H U < r) :
    raw E H f r (insert (applyGate o v) U) ≤ raw E H f r U + (2*r+1) := by
  by_cases hx : applyGate o v ∈ E
  · exact (waive hd hf hv hx hu).trans (Nat.le_add_right _ _)
  have hi := raw_eq E f (admits (applyGate o v) hu)
  rw [Terminal.stable hx] at hi
  have hh := Nat.mul_le_mul_left (2*r+1) (Terminal.grow H U (applyGate o v))
  rw [Nat.mul_succ] at hh
  have := raw_eq E f hu.le
  have := hits_mono E H f (Set.subset_insert (applyGate o v) U)
  omega

end Square

end QGCT.Gap.Tuple