module

public import QGCT.Coverage.Pool
public import QGCT.Coverage.Decomposition

/-!
# Exact sequential tests are subject to the coverage ceiling

These bounds are uniform over the ground field, the dimension and the
positive budget. They use neither inner products nor positivity of the
operators.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset
open QGCT.Coverage

namespace QGCT.MeetLift

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V] {n : ℕ} (L : MeetLift (Fn n) K V)

def deficit (s : Pool n) := L.rank Set.univ - L.rank sᶜ

theorem deficit_coverage :
    ∃ (Ω : Type) (_ : Fintype Ω) (w : Weights Ω) (A : Ω → Pool n),
      ∀ s : Pool n, (L.deficit s : ℝ) = value w A s := by
  obtain ⟨Ω, hΩ, a, A, ha⟩ := L.decompose
  let w : Weights Ω := ⟨fun i => a i, fun i => Nat.cast_nonneg _⟩
  refine ⟨Ω, hΩ, w, A, fun s => ?_⟩
  have h : L.rank (sᶜ) ≤ L.rank Set.univ :=
    Submodule.finrank_mono (L.range_mono (Set.subset_univ _))
  have ht := ha ∅
  simp only [Set.compl_empty, Set.empty_subset, ite_true] at ht
  rw [deficit, Nat.cast_sub h, ht, ha, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  unfold value Weights.total
  apply sum_congr rfl
  intro i _
  by_cases hh : s ⊆ A i <;> simp [ind, hh, w]

/-- It is enough to test a one-gate rank loss on the immediate input wires.
No ambient dimension or complexity restriction on the observations occurs. -/
theorem deficit_ceiling {b : ℕ} (hf : L.deficit (inputs n) = 0)
    (hs : ∀ (o : Op) (v : Fin (signature.Arity o) → Fn n),
      L.deficit (insert (applyGate o v) (Set.range v)) ≤ L.deficit (Set.range v) + b)
    (f : Fn n) : L.deficit {f} ≤ (40 + 2816*n)*b := by
  obtain ⟨Ω, hΩ, w, A, he⟩ := L.deficit_coverage
  have hf' : value w A (inputs n) = 0 := by rw [← he, hf, Nat.cast_zero]
  have hs' (o : Op) (v : Fin (signature.Arity o) → Fn n) :
      value w A (insert (applyGate o v) (Set.range v)) ≤ value w A (Set.range v) + b := by
    rw [← he, ← he]
    exact_mod_cast hs o v
  have h := ceiling_of_step w A (Nat.cast_nonneg b) hf' hs' f
  rw [← he] at h
  exact_mod_cast h

end QGCT.MeetLift
