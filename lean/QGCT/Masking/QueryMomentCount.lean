module

public import QGCT.Masking.QueryMomentEnergy
public import QGCT.Masking.QueryBitJoint

/-!
# Frequency of high readings

A multiplier bound for a single list controls the complete set of
tables at its upper network price, with an explicit finite threshold.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.Binary

open Amplifier

variable {n m t B R : ℕ} {u : BooleanFunction n} {z : Fin m → BitString n}

def high (D : Probe n m) (t : ℕ) := univ.filter (fun g => ¬ D.Below g t)

theorem mem_high {D : Probe n m} {g : BooleanFunction n} :
    g ∈ high D t ↔ ¬ D.Below g t := by simp [high]

theorem high_sum (u : BooleanFunction n) (z : Fin m → BitString n) (t : ℕ) :
    (#(high (labelled u z) t):ℝ) * m^(2*t) ≤ 2 * ∑ g, Moments.response t u z g := by
  have he (g) (hg : g ∈ high (labelled u z) t) :
      (m:ℝ)^(2*t) ≤ 2 * Moments.response t u z g := by
    rw [mem_high,Probe.Below,labelled_gain,not_lt] at hg
    exact hg
  rw [← nsmul_eq_mul,← sum_const,mul_sum]
  exact (sum_le_sum he).trans (sum_le_univ_sum_of_nonneg
    (fun g => mul_nonneg (by norm_num) (response_nonneg u z g)))

theorem high_bound (hb : Bounded B u z) (hm : 0 < m) (t : ℕ) :
    #(high (labelled u z) t) * B^(2*t) ≤
      2^(n+1) * (2*t)^t * Fintype.card (BooleanFunction n) := by
  have he := (high_sum u z t).trans_eq (congrArg (2 * ·) (total_response u z t))
  have h₁ := he.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (signed_bound (mass u z) t) (by positivity)) (by norm_num))
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (B:ℝ)^(2*t) by positivity)
  have h₃ := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (energy_nonneg _))
    (bounded_energy hb hm) t
  have h₄ := mul_le_mul_of_nonneg_right h₃
    (show 0 ≤ 2^(n+1) * (2*(t:ℝ))^t * Fintype.card (BooleanFunction n) by positivity)
  have hr : (#(high (labelled u z) t):ℝ) * B^(2*t) ≤
      2^(n+1) * (2*(t:ℝ))^t * Fintype.card (BooleanFunction n) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (m:ℝ)^(2*t))
    rw [pow_mul,pow_mul] at h₂
    rw [pow_mul,pow_mul]
    simp only [mul_pow,pow_succ] at h₂ h₄ ⊢
    linarith only [h₂,h₄]
  exact_mod_cast hr

theorem high_count (hb : Bounded B u z) (hm : 0 < m) (hB : 0 < B)
    (h : R * (2^(n+1)*(2*t)^t) ≤ B^(2*t)) :
    R * #(high (labelled u z) t) ≤ Fintype.card (BooleanFunction n) := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < B^(2*t))
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left R (high_bound hb hm t)).trans
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ h).trans_eq (Nat.mul_comm ..)

end Coherent.Binary

end QGCT.Masking
