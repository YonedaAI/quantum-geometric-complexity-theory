module

public import QGCT.Jets.Series

/-!
# Leading term and eventual sign

Signed cancellations are collected before selecting the smallest
surviving frequency. The resulting dichotomy holds for general
summable exponential sums with well-ordered frequencies.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology Classical

namespace QGCT.Jets

open Real
namespace Series

variable {f : ℕ → ℝ}

theorem collect (hf : Series f) :
    ∃ w : ℝ → ℝ, (Function.support w).IsWF ∧
      ∀ n, HasSum (fun t => w t * exp (-t)^n) (f n) := by
  obtain ⟨ι,a,c,ha,hs⟩ := hf
  let w := fun t => ∑' i : a ⁻¹' ({t} : Set ℝ), c i
  refine ⟨w,ha.mono ?_,fun n => ?_⟩
  · rw [Function.support_subset_iff]
    intro t ht
    by_contra hn
    have : IsEmpty (a ⁻¹' ({t} : Set ℝ)) := ⟨fun i => hn ⟨i,i.property⟩⟩
    exact ht tsum_empty
  refine ((hs n).tsum_fiberwise a).congr_fun fun t => ?_
  unfold w
  rw [← tsum_mul_right]
  exact tsum_congr fun i => by rw [show a i = t from i.property]

theorem leading (hf : Series f) (hn : f ≠ 0) :
    ∃ t c : ℝ, c ≠ 0 ∧ Tendsto (fun n => f n * exp t^n) atTop (𝓝 c) := by
  obtain ⟨w,hw,hs⟩ := hf.collect
  have hp : (Function.support w).Nonempty := by
    rw [Function.support_nonempty_iff]
    rintro rfl
    exact hn (funext fun n => by simpa using (hs n).tsum_eq.symm)
  let t := hw.min hp
  have hnz : w t ≠ 0 := hw.min_mem hp
  have ht : ∀ x, w x ≠ 0 → t ≤ x := fun _ hx => hw.min_le hp hx
  have sm : Summable w := by simpa using (hs 0).summable
  refine ⟨t,w t,hnz,?_⟩
  have hx (n : ℕ) : f n * exp t^n = ∑' x, w x * exp (t-x)^n := by
    rw [← (hs n).tsum_eq,← tsum_mul_right]
    refine tsum_congr fun x => ?_
    rw [sub_eq_add_neg,exp_add,mul_pow]
    ring
  simp only [hx]
  have sumid : (∑' x, if x=t then w t else 0) = w t := (hasSum_ite_eq t (w t)).tsum_eq
  have hc (x : ℝ) : Tendsto (fun n : ℕ => w x * exp (t-x)^n) atTop
      (𝓝 (if x=t then w t else 0)) := by
    by_cases he : x = t
    · simp [he]
    rw [ite_eq_right he]
    by_cases hz : w x = 0
    · simp [hz]
    have hl := lt_of_le_of_ne (ht x hz) (Ne.symm he)
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (t-x)).le
        (exp_lt_one_iff.mpr (sub_neg.mpr hl))).const_mul (w x)
  have hb : ∀ᶠ n : ℕ in atTop, ∀ x, ‖w x * exp (t-x)^n‖ ≤ ‖w x‖ := by
    refine Eventually.of_forall fun n x => ?_
    by_cases he : w x = 0
    · simp [he]
    rw [norm_mul,Real.norm_of_nonneg (pow_nonneg (exp_pos (t-x)).le n)]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (sub_nonpos.mpr (ht x he))))
  have hh := tendsto_tsum_of_dominated_convergence (absolute sm) hc hb
  rwa [sumid] at hh

theorem sign (hf : Series f) (hn : f ≠ 0) :
    (∀ᶠ n in atTop, 0 < f n) ∨ (∀ᶠ n in atTop, f n < 0) := by
  obtain ⟨t,c,hc,hl⟩ := hf.leading hn
  rcases lt_or_gt_of_ne hc with he|he
  · right
    filter_upwards [hl.eventually_lt_const he] with n hh
    exact neg_of_mul_neg_left hh (by positivity)
  left
  filter_upwards [hl.eventually_const_lt he] with n hh
  exact pos_of_mul_pos_left hh (by positivity)

end Series

end QGCT.Jets
