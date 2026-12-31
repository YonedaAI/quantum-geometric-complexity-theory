module

public import QGCT.TensorPricing.WebBuild

/-!
# The exact and amortized prices of a diagonal

In any pseudometric space the infimum over all finite graph layouts
has the half-perimeter rate, over every field. Whenever the median gap
is positive the ratio approaches that rate strictly from above.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter
open scoped Topology
open Real (log)

namespace QGCT.TensorPricing.Sites
open Triangle

variable {P : Type*} [PseudoMetricSpace P] (T : Sites P) (K : Type*) [Field K] {r : ℕ}

theorem half_pos : 0 < T.half := sum_pos (fun i _ => T.pos i) univ_nonempty

theorem price_lower (hr : 0 < r) : T.half*log r ≤ T.price K r := by
  simpa using T.price_gap K hr le_rfl T.zero_gap

theorem ratio_limit : Tendsto (fun r : ℕ => T.price K r / log r) atTop (𝓝 T.half) := by
  have ht := T.half_pos
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [eventually_gt_atTop 1] with r hr
    have hl : 0 < log r := Real.log_pos (by exact_mod_cast hr)
    exact hb.trans_le ((le_div_iff₀ hl).mpr (T.price_lower K (by omega)))
  · intro b hb
    let ε := (b-T.half)/(2*T.half)
    have he : 0 < ε := div_pos (sub_pos.mpr hb) (by positivity)
    filter_upwards [Spheres.small_bonds K he, eventually_gt_atTop 1] with r hr h₁
    obtain ⟨q,hq,hc⟩ := hr
    have hr₀ : 0 < r := by omega
    have hl : 0 < log r := Real.log_pos (by exact_mod_cast h₁)
    apply (div_lt_iff₀ hl).mpr
    apply lt_of_le_of_lt (csInf_le (T.cost_bdd K hr₀) (T.equal_bonds hr₀ hq))
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left hc (by positivity : 0 < 2*T.half))
    unfold ε
    field_simp
    ring

theorem overhead_vanishes :
    Tendsto (fun r : ℕ => (T.price K r - T.half*log r) / log r) atTop (𝓝 0) := by
  have h := (T.ratio_limit K).sub_const T.half
  rw [sub_self] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with r hr
  have hl : 0 < log r := Real.log_pos (by exact_mod_cast hr)
  simp [sub_div, mul_div_cancel_right₀ _ hl.ne']

theorem power_limit (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ => T.price K (r^n) / n) atTop (𝓝 (T.half*log r)) := by
  have ht : Tendsto (fun n : ℕ => r^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hr
  apply (((T.ratio_limit K).comp ht).mul_const (log r)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hl : 0 < log r := Real.log_pos (by exact_mod_cast (show 1 < r from hr))
  simp only [Function.comp_apply, Nat.cast_pow, Real.log_pow]
  field_simp

end QGCT.TensorPricing.Sites
