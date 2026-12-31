module

public import QGCT.Masking.QueryDenseDistinct

/-!
# One coherent experiment detecting every small edit of a reference

The reference is allowed to determine the experiment. The edited
table and its edit set do not enter the construction. The normalized
advantage is at least half the fraction of changed inputs.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Noise
open scoped Classical

namespace Coherent.Dense

open Cycles (row observed)

variable {n c t d k : ℕ} {f g : BooleanFunction n} {E : Experiment n k} {R ε : ℝ}

theorem averaged (hc : 0 < c) (he : 2*edits f g ≤ 2^n)
    (hl : ∀ a : Tuples n c, (2*edits (row f c a) (row g c a) - 1:ℝ) / (2*2^n) ≤
      E.accept (row g c a) - E.accept (row f c a)) :
    (edits f g:ℝ)/(2*2^n) ≤ (observed E g c - observed E f c)/(2^n)^c := by
  by_cases h : f = g
  · subst g
    simp [edits]
  have hp : 0 < edits f g := card_pos.mpr (by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp h
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩)
  rw [le_div_iff₀ (by positivity),observed,observed,← sum_sub_distrib]
  apply le_trans _ (sum_le_sum fun a _ => hl a)
  rw [← sum_div,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one,
    show Fintype.card (Tuples n c) = (2^n)^c by simp [Tuples,BitString]]
  push_cast
  rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right (by positivity)]
  have hm : 1 ≤ (edits f g:ℝ) := by exact_mod_cast hp
  linarith only [mean_edits hc he,mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ (2^n)^c)]

theorem leakage (hc : 0 < c) (he : 0 ≤ ε) (hl : ((2:ℝ)^n)^c * ε ≤ 1)
    (g : BooleanFunction n) :
    #(catalogue g c) * ε ≤ 1 ∧ #(catalogue g c) * ε^2 ≤ 1/(2:ℝ)^n := by
  have hh : (#(catalogue g c):ℝ) ≤ (2^n)^c := by exact_mod_cast card g c
  have hp := (mul_le_mul_of_nonneg_right hh he).trans hl
  refine ⟨hp,?_⟩
  rw [sq,← mul_assoc]
  apply (mul_le_of_le_one_left he hp).trans
  rw [le_div_iff₀ (by positivity),mul_comm]
  have hm : (2:ℝ)^n ≤ (2^n)^c :=
    le_self_pow₀ (one_le_pow₀ (by norm_num)) hc.ne'
  exact (mul_le_mul_of_nonneg_right hm he).trans hl

theorem detects (hc : 0 < c) (ht : 0 < t) (hk : t ≤ k) (hg : Oscillation.Good d g)
    (hd : 2*c ≤ d) (hR : 0 ≤ R) (hr : 2*c*R ≤ 2^n)
    (hl : ((2:ℝ)^n)^c * (amplitude n d R/2^n)^t ≤ 1) :
    ∃ E : Experiment n k, Realizes E (catalogue g c) t ∧
      ∀ f, (edits f g:ℝ) ≤ R →
        (edits f g:ℝ)/(2*2^n) ≤ (observed E g c - observed E f c)/(2^n)^c := by
  let ε := (amplitude n d R/2^n)^t
  have he : 0 ≤ ε := pow_nonneg (div_nonneg (amplitude_nonneg n d hR) (by positivity)) _
  obtain ⟨hj,hh⟩ := leakage hc he hl g
  obtain ⟨E,hE⟩ := realize hk he hj (fun _ hu _ hv h =>
    pow_le_pow_left₀ (abs_nonneg _) (distinct_bias hg hd hR hu hv h) _)
  refine ⟨E,hE,fun f hf => ?_⟩
  have hm : 2*c*edits f g ≤ 2^n := by
    exact_mod_cast (mul_le_mul_of_nonneg_left hf (by positivity : (0:ℝ) ≤ 2*c)).trans hr
  apply averaged hc ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 2 hc)).trans hm)
  intro a
  apply hE.loss ht (catalogued g a) _ hh
  · exact fun _ hu h => pow_le_pow_left₀ (abs_nonneg _) (perturb hg hd hf hu a h) _
  rw [mul_assoc] at hm
  exact (Nat.mul_le_mul_left 2 (row_edits f g a)).trans hm

end Coherent.Dense

end QGCT.Masking
