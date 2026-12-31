module

public import QGCT.Masking.QueryDenseBounds

/-!
# Precision and radius parameters for the separation

The rate λ controls the size of the edit sphere. A margin at the
limiting rate max(1,2/b) gives a nearby admissible rate and another
precision base strictly larger than b.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Topology
open scoped Classical

namespace Coherent.Dense

variable {a b z : ℝ} {c t : ℕ}

theorem root_gt : 1 < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem base_lt (ha : a < 2) : base a < 2 := by
  exact max_lt (by rw [Real.sqrt_lt (by norm_num) (by norm_num)];norm_num) ha

theorem rate_pos (ha : 0 < a) (c : ℕ) : 0 < rate a c :=
  mul_pos ha (pow_pos (base_pos _) c)

theorem limit_lt (hb : 1 < b) : max 1 (2/b) < 2 := by
  apply max_lt (by norm_num)
  rw [div_lt_iff₀ (by linarith)]
  linarith

theorem margin (hc : 0 < c) (hb : 1 < b) (he : b^2 < 2^(c+2)) :
    rate (max 1 (2/b)) c * b < 2^(c+1) := by
  have hp := zero_lt_one.trans hb
  rcases le_total (2/b) 1 with h|h
  · rw [max_eq_left h,rate,base,max_eq_left root_gt.le,one_mul]
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow,← pow_mul,mul_comm c 2,pow_mul,Real.sq_sqrt (by norm_num),← pow_mul,
      show (c+1)*2 = c+(c+2) by omega,pow_add]
    exact mul_lt_mul_of_pos_left he (by positivity)
  have ht := base_lt (limit_lt hb)
  rw [max_eq_right h] at ht ⊢
  rw [rate,mul_right_comm,div_mul_cancel₀ _ hp.ne',pow_succ']
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ht (base_pos _).le hc.ne') (by norm_num)

theorem choose_rate (hb : 1 < b) (he : rate (max 1 (2/b)) c * z < 2^(c+1)) :
    ∃ a : ℝ, 1 < a ∧ a < 2 ∧ 2 < a*b ∧ rate a c * z < 2^(c+1) := by
  let l := max 1 (2/b)
  have ht : Tendsto (fun a => rate a c * z) (𝓝[>] l) (𝓝 (rate l c * z)) :=
    (show Continuous (fun a => rate a c * z) by unfold rate base; fun_prop).continuousWithinAt
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] l) (𝓝 l) := continuousWithinAt_id
  obtain ⟨a,ha,hl,hr⟩ := (eventually_mem_nhdsWithin.and
    ((hi.eventually_lt_const (limit_lt hb)).and (ht.eventually_lt_const he))).exists
  have hh : max 1 (2/b) < a := ha
  exact ⟨a,(le_max_left ..).trans_lt hh,hl,
    (div_lt_iff₀ (by linarith : 0 < b)).mp ((le_max_right ..).trans_lt hh),hr⟩

theorem choose_precision (hc : 0 < c) (hb : 1 < b) (he : b^2 < 2^(c+2)) :
    ∃ z : ℝ, b < z ∧ rate (max 1 (2/b)) c * z < 2^(c+1) := by
  have hp := rate_pos (show 0 < max 1 (2/b) from zero_lt_one.trans_le (le_max_left ..)) c
  obtain ⟨z,hz,hl⟩ := exists_between ((lt_div_iff₀' hp).mpr (margin hc hb he))
  exact ⟨z,hz,(lt_div_iff₀' hp).mp hl⟩

theorem choose_queries (ha : a < 2) (c : ℕ) :
    ∃ t : ℕ, 0 < t ∧ 2^c * (base a)^t < 2^t := by
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt ((2:ℝ)^c) ((one_lt_div (base_pos a)).mpr (base_lt ha))
  have hp : 0 < t := by
    by_contra! hu
    rw [show t = 0 by omega,pow_zero] at ht
    exact ht.not_ge (one_le_pow₀ (by norm_num))
  rw [div_pow,lt_div_iff₀ (pow_pos (base_pos _) _)] at ht
  exact ⟨t,hp,ht⟩

end Coherent.Dense

end QGCT.Masking
