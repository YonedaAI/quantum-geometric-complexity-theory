module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Algebraic independence by descent of all partial derivatives
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset Filter Topology MvPolynomial

namespace QGCT.Lacunary

variable {ι : Type*}

theorem derivative_lt (p : MvPolynomial ι ℚ) (i : ι) (hn : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  have he := support_nonempty.mpr hn
  unfold totalDegree
  rw [← Finset.sup'_eq_sup he]
  rw [Finset.sup'_lt_iff]
  intro m hm
  rw [mem_support_iff,coeff_pderiv] at hm
  have ht := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hm))
  change Finsupp.degree (m + Finsupp.single i 1) ≤ _ at ht
  rw [map_add,Finsupp.degree_single] at ht
  exact ht

theorem no_derivatives (p : MvPolynomial ι ℚ) (h : ∀ i, pderiv i p = 0) :
    p = C (p.coeff 0) := by
  ext m
  rcases eq_or_ne m 0 with rfl|hm
  · simp
  rw [coeff_C,ite_eq_right hm]
  obtain ⟨i,hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! hx
    exact hm (Finsupp.ext hx)
  have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (by omega)
  have ha := coeff_pderiv (i := i) p (m - Finsupp.single i 1)
  rw [h i,tsub_add_cancel_of_le hle] at ha
  simp only [AddMonoidAlgebra.coeff_zero] at ha
  exact (mul_eq_zero.mp ha.symm).resolve_right (by positivity)

theorem descent {x : ι → ℝ}
    (h : ∀ p : MvPolynomial ι ℚ, aeval x p = 0 → ∀ i, aeval x (pderiv i p) = 0) :
    AlgebraicIndependent ℚ x := by
  rw [algebraicIndependent_iff]
  intro p hp
  generalize hn : p.totalDegree = n
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    have hd (i) : pderiv i p = 0 := by
      by_contra h'
      exact h' (ih _ (hn ▸ derivative_lt p i h') _ (h p hp i) rfl)
    have hc := no_derivatives p hd
    rw [hc,aeval_C] at hp
    have hp := (map_eq_zero_iff _ (algebraMap ℚ ℝ).injective).mp hp
    rw [hc,hp,map_zero]

end QGCT.Lacunary
