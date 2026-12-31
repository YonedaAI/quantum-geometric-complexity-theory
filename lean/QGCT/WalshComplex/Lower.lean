module

public import QGCT.WalshComplex.Dual

/-!
# Joint price and dimension bound with complex factors
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.WalshComplex

open Cslib QGCT.Walsh Matrix
open scoped ComplexConjugate InnerProductSpace

variable {d r : ℕ} {B θ a : ℝ} {I J S : Type} [Fintype S]

theorem support (hθ : θ ≤ 1) {e : ℝ} (he : e ∈ errors d r B) :
    ((2:ℝ)^d)^2 ≤ (2:ℝ)^d * credit r B θ (2^d) + e := by
  obtain ⟨A, hr, hb, rfl⟩ := he
  have hm : 0 ≤ sizeSq A := by unfold sizeSq; positivity
  have hh : (corr A)^2 ≤ (2:ℝ)^d * r * sizeSq A := by
    apply (rank_dual A).trans
    rw [← mul_assoc, mul_comm (A.rank:ℝ)]
    have hj : (A.rank:ℝ) ≤ r := by exact_mod_cast hr
    gcongr
  have h : (θ*corr A)^2 ≤ θ^2 * ((2:ℝ)^d*r) * sizeSq A := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg θ)).trans_eq (by ring)
  have hs := estimate (by positivity) hm h
  have hp := mul_le_mul_of_nonneg_left (norm_dual hb) (sub_nonneg.mpr hθ)
  rw [dist_formula, credit]
  linarith only [hs, hp]

theorem bound (hθ : θ ≤ 1) (hp : B * Real.sqrt (2^d) = θ*r ∨ θ = 1)
    {e : ℝ} (he : e ∈ errors d r B) : optimum d r θ ≤ e := by
  have h := support hθ he
  have ht : credit r B θ (2^d) = r * (2*θ-θ^2) := by
    rw [credit, mul_assoc (2*(1-θ))]
    rcases hp with h0|h0 <;> rw [h0] <;> ring
  rw [ht, ← mul_assoc] at h
  exact sub_le_iff_le_add'.mpr h
end QGCT.WalshComplex
