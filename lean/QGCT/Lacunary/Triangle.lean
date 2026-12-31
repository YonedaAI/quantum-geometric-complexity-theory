module

public import QGCT.Lacunary.Secant

/-!
# Triangular secants force full algebraic independence
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset Filter Topology MvPolynomial

namespace QGCT.Lacunary

variable {ι : Type*} {x : ι → ℝ} {p : MvPolynomial ι ℚ}

/-- A strictly ordered system of directions, one for each observable. -/
structure Directions (ι : Type*) where
  degree : ι → ℕ
  distinct : Function.Injective degree
  row : ι → ι → ℝ
  diag : ∀ i, row i i ≠ 0
  lower : ∀ i j, degree i < degree j → row i j = 0

namespace Directions

variable (D : Directions ι)

theorem finite (i : ι) : {j | D.degree j ≤ D.degree i}.Finite :=
  (Set.finite_Iic _).preimage D.distinct.injOn

def band (i : ι) := (D.finite i).toFinset

@[simp] theorem mem (i j : ι) : j ∈ D.band i ↔ D.degree j ≤ D.degree i := by simp [band]

theorem resolve (h : ∀ i, slope (D.band i) (D.row i) x p = 0) :
    ∀ i, aeval x (pderiv i p) = 0 := by
  intro i
  generalize he : D.degree i = n
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    have hi := h i
    unfold slope at hi
    rw [sum_eq_single_of_mem i ((D.mem i i).mpr le_rfl)] at hi
    · exact (mul_eq_zero.mp hi).resolve_left (D.diag i)
    intro j hj hn
    have lt := lt_of_le_of_ne ((D.mem i j).mp hj) (fun e => hn (D.distinct e))
    rw [ih _ (lt.trans_eq he) j rfl,mul_zero]

theorem full (h : ∀ p : MvPolynomial ι ℚ, aeval x p = 0 → ∀ i,
    ∃ (y : ℕ → ι → ℝ) (u : ℕ → ℝ), Tendsto y atTop (𝓝 x) ∧ Tendsto u atTop (𝓝 0) ∧
    ∃ᶠ n in atTop, u n ≠ 0 ∧ aeval (y n) p = 0 ∧ aeval (y n + u n • D.row i) p = 0) :
    AlgebraicIndependent ℚ x := by
  refine descent fun p hp => D.resolve fun i => ?_
  obtain ⟨y,u,hy,hu,hf⟩ := h p hp i
  exact tangent (fun j hj => D.lower i j (lt_of_not_ge (mt (D.mem i j).mpr hj))) hy hu hf

end Directions

end QGCT.Lacunary
