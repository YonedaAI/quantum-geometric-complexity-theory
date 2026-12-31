module

public import QGCT.Gap.GuardMaskJoin

/-!
# Relative savings independent of the number of named bits

The reference is the complement of parity on d+1 fresh
bits. The relative gap increases by at least m/2 minus
a constant and the initial excess over support. There
is no loss growing with d.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

namespace Scatter

open BooleanSemantics Slices
open Slices.Lift (front rear)

variable {h : Wire n} {u : Wire (n+r)} {d N : ℕ}



theorem relation (g : Wire r) (m d : ℕ) :
    Xor.hard g m d = fun s => Xor.easy r m d s ^^ (true ^^ (chain g m ∘ Xor.suffix (r+7*m) d) s) := by
  induction d with
  | zero => funext x; simp [Xor.hard,Xor.easy,maskParity,Xor.suffix]
  | succ d ih =>
    funext x
    change (x 0 ^^ Xor.hard g m d (Fin.tail x)) =
      ((x 0 ^^ Xor.easy r m d (Fin.tail x)) ^^
        (true ^^ chain g m (Xor.suffix _ d (Fin.tail x))))
    rw [ih]
    simp

theorem hard_batch (g : Wire r) (m d N : ℕ) :
    batchCost {Xor.hard g m d} N + m*(N/2) ≤
      batchCost {Xor.easy r m d} N + batchCost {g} N + N*(11*m+4) := by
  have h := merge_batch (Xor.easy r m d) (chain g m ∘ Xor.suffix (r+7*m) d) N true
  rw [←relation] at h
  have := Lift.batch_project _ (Xor.suffix_coords _ d) (chain g m) N
  have := chain_batch g m N
  rw [Nat.mul_add]
  omega

theorem hard_price (g : Wire r) (m d : ℕ) :
    maximumPrice {Xor.hard g m d} + m/2 ≤
      maximumPrice {Xor.easy r m d} + maximumPrice {g} + (11*m+4:ℕ) := by
  have h := merge_price (Xor.easy r m d) (chain g m ∘ Xor.suffix (r+7*m) d) true
  rw [←relation] at h
  have hh := Voting.maximum_singleton (Xor.suffix _ d) (chain g m)
  have hl := Voting.maximum_cost (Voting.coordinates (Xor.suffix (r+7*m) d))
  rw [← batchCost_one,Lift.batch_inputs (Xor.suffix_coords _ _)] at hl
  push_cast at hl ⊢
  linarith only [h,hh,hl,chain_price g m]

theorem savings (hg : ∃ x, g x = false) (m d N : ℕ) :
    batchCost {Xor.hard g m (d+1)} N + N*poolCost {Xor.easy r m (d+1)} +
      N*(Support.support g).card + m*(N/2) ≤
      N*poolCost {Xor.hard g m (d+1)} + batchCost {Xor.easy r m (d+1)} N +
      batchCost {g} N + N*5 := by
  have he := Nat.mul_le_mul_left N (Xor.easy_cost r m d)
  have hl := Nat.mul_le_mul_left N (masked hg m d)
  have hh := hard_batch g m (d+1) N
  rw [Nat.mul_add] at he hh
  rw [Nat.mul_add,Nat.mul_add] at hl
  omega

theorem gap (hg : ∃ x, g x = false) (m d : ℕ) :
    Xor.saving (Xor.easy r m (d+1)) + m/2 + (Support.support g).card ≤
      Xor.saving (Xor.hard g m (d+1)) + maximumPrice {g} + 5 := by
  have he : (poolCost {Xor.easy r m (d+1)}:ℝ) ≤ 4*d+1 := by exact_mod_cast Xor.easy_cost r m d
  have hl : 4*(d:ℝ) + (Support.support g).card + 11*m ≤ poolCost {Xor.hard g m (d+1)} :=
    by exact_mod_cast masked hg m d
  have hh := hard_price g m (d+1)
  push_cast at hh
  unfold Xor.saving
  linarith only [hl,hh,he]

end Scatter


end QGCT.Gap.PairTests.Isolation.Guard
