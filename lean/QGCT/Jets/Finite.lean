module

public import QGCT.Jets.Derivatives

/-!
# A constant-coefficient annihilator for a bounded band
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology Classical

namespace QGCT.Jets

open Polynomial Finset Real

def annihilator (g : ℕ → ℝ) (K : ℕ) := ∏ k ∈ range (K+1), (X - C (g k))

theorem annihilator_ne (g : ℕ → ℝ) (K : ℕ) : annihilator g K ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _

theorem annihilator_root (g : ℕ → ℝ) {k K : ℕ} (hk : k ≤ K) :
    eval (g k) (annihilator g K) = 0 := by
  rw [annihilator,eval_prod]
  exact prod_eq_zero (mem_range.mpr (Nat.lt_succ_of_le hk)) (by simp)

theorem finite_obstruction {ι : Type} {v : ℕ → ι → ℝ} {q : ℝ[X]} (hq : q ≠ 0)
    (hz : ∀ x, ∑ r ∈ q.support, q.coeff r * v r x = 0) :
    ¬LinearIndependent ℝ v := by
  intro hi
  have he : ∑ r ∈ q.support, q.coeff r • v r = 0 := by
    ext x
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using hz x
  obtain ⟨r,hr⟩ := support_nonempty.mpr hq
  exact (mem_support_iff.mp hr) (linearIndependent_iff'.mp hi _ _ he _ hr)

namespace Law

variable {p g : ℕ → ℝ} (h : Law p g)
include h

theorem annihilates {q : ℝ[X]} (hr : ∀ j, p j ≠ 0 → eval (g j) q = 0) (x : ℝ) :
    ∑ r ∈ q.support, q.coeff r * jet p g r x = 0 := by
  have hs := hasSum_sum (s := q.support)
    (fun r _ => (h.has_jet r x).mul_left (q.coeff r))
  apply HasSum.unique hs
  refine hasSum_zero.congr_fun fun j => ?_
  change ∑ r ∈ q.support, q.coeff r * Jets.term p g r j x = 0
  calc
    _ = p j * eval (g j) q * exp (g j*x) := by
      rw [eval_eq_sum,sum_def,mul_sum,sum_mul]
      apply sum_congr rfl
      intro r _
      unfold Jets.term Jets.coeff
      ring
    _ = 0 := by by_cases hj : p j = 0 <;> simp [hj,hr j]

theorem dependence {K : ℕ} (hk : ∀ k, p k ≠ 0 → k ≤ K) :
    ¬LinearIndependent ℝ (fun r => iteratedDeriv r (signal p g)) := by
  apply finite_obstruction (annihilator_ne g K)
  simp only [h.derivatives]
  exact h.annihilates fun _ he => annihilator_root g (hk _ he)

theorem sampled_dependence {K : ℕ} (hk : ∀ k, p k ≠ 0 → k ≤ K)
    {ι : Type} (time : ι → ℕ) :
    ¬LinearIndependent ℝ (fun r i => heat p g r (time i)) := by
  apply finite_obstruction (annihilator_ne g K)
  intro i
  simpa only [jet_sample] using h.annihilates (q := annihilator g K)
    (fun _ he => annihilator_root g (hk _ he)) (-(time i:ℝ))

end Law

end QGCT.Jets
