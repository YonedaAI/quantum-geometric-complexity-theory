module

public import QGCT.Return.Feasible

/-!
# The exact cost of fitting the public clock on any finite sample of closed points
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Return

open Cslib Matrix QGCT.GeometricComplexity
open FiniteField QGCT.Langlands.Arithmetic QGCT.Cycles QGCT.Cycles.Switching
variable {X α : Type*} [Fintype X] [DecidableEq X]
    (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

variable (D : Network α X) (s z : X) (S : Set α)

variable {k} in
def retained (L : ℕ) (F : Finset (Place k)) := ∑ P ∈ F, if Blind L P then 0 else degree P

def losses (F : Finset (Place k)) :=
  {b : ℕ | ∃ ρ : Parameter k p D z, Allowed k p s S ρ ∧
    errors k F (report k p ρ) (report k p (benchmark k p D z)) = b}

theorem dichotomy (F : Finset (Place k)) (ρ : Parameter k p D z) (ha : Allowed k p s S ρ) :
    errors k F (report k p ρ) (report k p (benchmark k p D z)) =
      if Fixed k p ρ then 0 else retained (lap D z) F := by
  by_cases h : Fixed k p ρ
  · simp [errors,compare_at k p ha,h]
  simp [errors,retained,compare_at k p ha,h]

theorem minimum_loss (F : Finset (Place k)) :
    IsLeast (losses k p D s z S F) (if z ∈ reach S D {s} then 0 else retained (lap D z) F) := by
  split
  · rename_i h
    obtain ⟨ρ,ha,hf⟩ := (feasible k p D s z S).mpr h
    exact ⟨⟨ρ,ha,(dichotomy k p D s z S F ρ ha).trans (ite_eq_left hf)⟩,
      fun _ _ => Nat.zero_le _⟩
  rename_i h
  have hc (ρ : Parameter k p D z) (ha : Allowed k p s S ρ) :
      errors k F (report k p ρ) (report k p (benchmark k p D z)) = retained (lap D z) F :=
    (dichotomy k p D s z S F ρ ha).trans (ite_eq_right (fun he =>
      h ((feasible k p D s z S).mp ⟨ρ,ha,he⟩)))
  obtain ⟨ρ,ha⟩ := inhabited k p D s z S
  refine ⟨⟨ρ,ha,hc ρ ha⟩,?_⟩
  rintro _ ⟨σ,hσ,rfl⟩
  exact (hc σ hσ).ge

theorem split_minimum {m : ℕ} (a : ℕ) (hm : Odd m) :
    IsLeast (losses k p D s z S (splitPlaces k (2^a*m)))
      (if z ∈ reach S D {s} then 0 else Nat.card k ^ (Nat.gcd (2^a) (lap D z) * m)) := by
  have hr : retained (lap D z) (splitPlaces k (2^a*m)) =
      Nat.card k ^ (Nat.gcd (2^a) (lap D z)*m) := by
    rw [← population k (show 0 < lap D z from Nat.succ_pos _) a hm,
        retained,visible,Finset.sum_filter]
    simp
  rw [←hr]
  exact minimum_loss ..
end QGCT.Return
