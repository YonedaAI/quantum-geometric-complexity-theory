module

public import QGCT.BooleanSemantics.Jets

/-!
# Local tests for Boolean descent

A statistic of formal polynomials is a statistic of the Boolean function precisely
when every translated monomial multiple of a Boolean relation is invisible to it.
For linear maps the test reduces to equalities of adjacent-degree monomials.
-/

@[expose] public section

noncomputable section

namespace QGCT.BooleanSemantics

open MvPolynomial Finset
open Cslib.BitString (boolIdeal X_sq_sub_X_mem_boolIdeal bitPoint multilinearExtension
  indicatorPoly sub_multilinearExtension_mem_boolIdeal)

variable {ι R β : Type*} [CommRing R]

/-- A statistic descends if it is constant on cosets of the Boolean ideal. -/
def Descends (F : MvPolynomial ι R → β) : Prop :=
  ∀ p q, p - q ∈ boolIdeal ι R → F p = F q

/-- Local descent for general, possibly nonlinear, statistics. The base point and
the monomial multiplier are both quantified. -/
theorem descends_iff_local (F : MvPolynomial ι R → β) :
    Descends F ↔ ∀ (p : MvPolynomial ι R) (i : ι) (m : ι →₀ ℕ) (a : R),
      F (p + monomial m a * (X i ^ 2 - X i)) = F p := by
  constructor
  · intro h p i m a
    apply h
    rw [add_sub_cancel_left]
    exact Ideal.mul_mem_left _ _ (X_sq_sub_X_mem_boolIdeal ι R i)
  · intro h p q hpq
    have ha (x : MvPolynomial ι R) (hx : x ∈ boolIdeal ι R) :
        ∀ r b, F (r + b * x) = F r := by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        intro r b
        induction b using MvPolynomial.induction_on' generalizing r with
        | monomial m a => exact h r i m a
        | add b c hb hc => rw [add_mul, ← add_assoc, hc, hb]
      | zero => simp
      | add x y _ _ hx hy =>
        intro r b
        rw [mul_add, ← add_assoc, hy, hx]
      | smul a x _ hx =>
        intro r b
        rw [smul_eq_mul, ← mul_assoc, hx]
    simpa using ha _ hpq q 1

variable {V : Type*} [AddCommGroup V] [Module R V]

/-- For a linear evaluator one can discard both the translation and the scalar. -/
theorem linear_descends_iff_local (T : MvPolynomial ι R →ₗ[R] V) :
    Descends T ↔ ∀ (i : ι) (m : ι →₀ ℕ),
      T (monomial m 1 * X i ^ 2) = T (monomial m 1 * X i) := by
  rw [descends_iff_local]
  constructor
  · intro h i m
    simpa only [zero_add, mul_sub, map_sub, map_zero, sub_eq_zero] using h 0 i m 1
  · intro h p i m a
    have he : monomial m a = (C a * monomial m 1 : MvPolynomial ι R) := by
      rw [C_mul_monomial, mul_one]
    rw [he, mul_assoc, C_mul', map_add, map_smul, mul_sub, map_sub, h, sub_self,
      smul_zero, add_zero]

/-- Every linear evaluator on the finite Boolean quotient is a weighted sum of
point evaluations. The weights are fixed by the Boolean indicator polynomials. -/
theorem Descends.linear_expansion [Fintype ι] [DecidableEq ι]
    {T : MvPolynomial ι R →ₗ[R] V} (h : Descends T) (p : MvPolynomial ι R) :
    T p = ∑ x : ι → Bool, eval (bitPoint x) p • T (indicatorPoly x) := by
  rw [h _ _ (sub_multilinearExtension_mem_boolIdeal p), multilinearExtension, map_sum]
  exact sum_congr rfl fun x _ => by rw [C_mul', map_smul]

/-- Positive degrees cannot survive in separate graded summands. Disjointness of
successive *positive* summands already suffices. -/
theorem graded_descends_iff (T : MvPolynomial ι R →ₗ[R] V) (G : ℕ → Submodule R V)
    (hsep : ∀ d, 0 < d → Disjoint (G d) (G (d + 1)))
    (hgrade : ∀ d p, p.IsHomogeneous d → T p ∈ G d) :
    Descends T ↔ ∀ p, T p = p.coeff 0 • T 1 := by
  constructor
  · intro h p
    have hz (d : ℕ) (hd : 0 < d) (a : MvPolynomial ι R) (ha : a.IsHomogeneous d) :
        T a = 0 := by
      obtain ⟨r, hr, hmem⟩ := exists_homogeneous_lift
        (ha.coeff_eq_zero (d := 0) (by simpa using hd.ne))
        (ha.totalDegree_le.trans (Nat.le_succ d))
      exact Submodule.disjoint_def.mp (hsep d hd) _ (hgrade _ _ ha)
        ((h _ _ hmem) ▸ hgrade _ r hr)
    conv_lhs => rw [← sum_homogeneousComponent p, map_sum]
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _)), homogeneousComponent_zero]
    · exact congrArg T (mul_one (C (p.coeff 0) : MvPolynomial ι R)).symm |>.trans
        (by rw [C_mul', map_smul])
    · exact fun d _ hd => hz d (Nat.pos_of_ne_zero hd) _ (homogeneousComponent_isHomogeneous _ _)
  · intro h p q hpq
    rw [h p, h q, coeff_zero_eq_of_sub_mem_boolIdeal hpq]

end QGCT.BooleanSemantics
