module

public import QGCT.Masking.NoiseCenter

/-!
# Bounding the linear coefficient by the logarithm of the total mass

For a real polynomial bounded by E on the unit interval about zero,
assume the total absolute coefficient mass is at most E². Keep odd
terms and truncate at k, where 2^k ≥ E. The omitted terms cost at
most E on the half interval. The centered difference bound applied
after dividing by the variable gives a bound of 8 k E.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Noise.Center

variable {I : Type*} {s : Finset I} {c : I → ℝ} {j : I → ℕ} {k : ℕ} {E : ℝ}

theorem odd_part (h : ∀ t : ℝ, |t| ≤ 1 → |∑ u ∈ s, c u * t^j u| ≤ E)
    (t : ℝ) (ht : |t| ≤ 1) : |∑ u ∈ s with Odd (j u), c u * t^j u| ≤ E := by
  have he : 2 * (∑ u ∈ s with Odd (j u), c u * t^j u) =
      (∑ u ∈ s, c u*t^j u) - ∑ u ∈ s, c u*(-t)^j u := by
    rw [sum_filter,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    rcases Nat.even_or_odd (j u) with hh|hh
    · rw [ite_eq_right (Nat.not_odd_iff_even.mpr hh),hh.neg_pow]
      ring
    rw [ite_eq_left hh,hh.neg_pow]
    ring
  have hh := (abs_sub _ _).trans (add_le_add (h t ht) (h (-t) (by simpa using ht)))
  rw [← he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
  linarith

theorem tail (he : 0 ≤ E) (hc : ∑ u ∈ s, |c u| ≤ E^2) (hk : E ≤ 2^k)
    {T : Finset I} (hT : T ⊆ s) (hd : ∀ u ∈ T, k ≤ j u)
    {t : ℝ} (ht : |t| ≤ 1/2) : |∑ u ∈ T, c u*t^j u| ≤ E := by
  have h₁ : |t| ≤ 1 := by linarith
  calc
    _ ≤ ∑ u ∈ T, |c u*t^j u| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ T, |c u| * (1/2:ℝ)^k := by
      apply sum_le_sum
      intro u hu
      rw [abs_mul,abs_pow]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_of_le_one (abs_nonneg _) h₁ (hd u hu)).trans
          (pow_le_pow_left₀ (abs_nonneg _) ht _)) (abs_nonneg _)
    _ ≤ E^2*(1/2:ℝ)^k := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg hT
        (fun _ _ _ => abs_nonneg _)).trans hc) (by positivity)
    _ ≤ E := by
      rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),sq]
      exact mul_le_mul_of_nonneg_left hk he

theorem slope (he : 0 ≤ E) (hk : 0 < k) (hE : E ≤ 2^k)
    (hc : ∑ u ∈ s, |c u| ≤ E^2)
    (h : ∀ t : ℝ, |t| ≤ 1 → |∑ u ∈ s, c u * t^j u| ≤ E) :
    |∑ u ∈ s with j u = 1, c u| ≤ 8*k*E := by
  let U := s.filter fun u => Odd (j u)
  let T := U.filter fun u => j u ≤ k
  have ho (u) (hu : u ∈ T) : Odd (j u) := (mem_filter.mp (mem_filter.mp hu).1).2
  have hd (u) (hu : u ∈ T) : j u - 1 < k := by have := (mem_filter.mp hu).2;omega
  have hb (t : ℝ) (ht : |t| ≤ 1/2) :
      |t * ∑ u ∈ T, c u * t^(j u-1)| ≤ 2*E := by
    have h₁ := odd_part h t (by linarith)
    have h₂ := tail (j := j) he hc hE
      ((filter_subset (fun u => ¬ j u ≤ k) U).trans (filter_subset _ s))
      (fun _ hu => (lt_of_not_ge (mem_filter.mp hu).2).le) ht
    have hh := (abs_sub _ _).trans (add_le_add h₁ h₂)
    rw [show ∑ u ∈ s with Odd (j u), c u*t^j u = ∑ u ∈ U, c u*t^j u from rfl,
      ← sum_filter_add_sum_filter_not U (fun u => j u ≤ k),add_sub_cancel_right,← two_mul] at hh
    refine le_trans (le_of_eq (congrArg abs ?_)) hh
    rw [mul_sum]
    apply sum_congr rfl
    intro u hu
    rw [mul_left_comm,← pow_succ',Nat.sub_add_cancel (ho u hu).pos]
  have hh := polynomial T c (fun u => j u-1) hk hd hb
  have heq : ∑ u ∈ T, c u * (0:ℝ)^(j u - 1) = ∑ u ∈ s with j u = 1, c u := by
    simp only [T,U,sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases hu : j u = 1
    · simp [hu,hk.ne']
    by_cases hf : Odd (j u)
    · have hp : j u - 1 ≠ 0 := by have := hf.pos;omega
      simp [hu,zero_pow hp]
    simp [hu,hf]
  rw [heq] at hh
  exact hh.trans (by apply le_of_eq; ring)

end Noise.Center

end QGCT.Masking
