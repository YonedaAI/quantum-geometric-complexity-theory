module

public import QGCT.NameGrowth.Profile

/-!
# A common exponential tilt for the two length-deviation tails
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Real
open scoped Topology

namespace QGCT.NameGrowth

theorem cut_limit {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun L : ℕ => (cutLength x L:ℝ) / √(L:ℝ)) atTop (𝓝 x) := by
  have h := (tendsto_const_nhds.div_atTop root_grows (a:=(1:ℝ))).const_sub x
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [root_grows.eventually (eventually_gt_atTop 0)] with L hL
    rw [le_div_iff₀ hL,sub_mul,div_mul_cancel₀ _ hL.ne']
    unfold cutLength
    linarith only [Nat.lt_floor_add_one (x * √(L:ℝ))]
  filter_upwards [root_grows.eventually (eventually_gt_atTop 0)] with L hL
  exact (div_le_iff₀ hL).mpr (Nat.floor_le (mul_nonneg hx hL.le))

lemma profile_cut_limit (c : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun L : ℕ => profile c ((cutLength x L:ℝ) / √(L:ℝ))) atTop (𝓝 (profile c x)) :=
  ((cut_limit hx).const_mul (-(8 * scale c))).rexp.const_mul _

/-- The quadratic remainder in the exponential leaves a strict
negative margin for both signs at the same positive parameter. -/
theorem tilt_choice (c : ℕ) {x δ : ℝ} (hx : 0 ≤ x) (hd : 0 < δ) :
    ∃ θ η : ℝ, 0 < θ ∧ 0 < η ∧ ∀ᶠ L : ℕ in atTop,
      (exp θ - 1) * profile c ((cutLength x L:ℝ) / √(L:ℝ)) - θ * (profile c x + δ) ≤ -η ∧
      (exp (-θ) - 1) * profile c ((cutLength x L:ℝ) / √(L:ℝ)) + θ * (profile c x - δ) ≤ -η := by
  have hp : 0 < profile c x := mul_pos (scale_pos c) (exp_pos _)
  let θ := min 1 (δ / (2 * profile c x))
  have ht : 0 < θ := lt_min zero_lt_one (by positivity)
  have hs : |θ| ≤ 1 := by rw [abs_of_pos ht];exact min_le_left _ _
  have hq : θ^2 * profile c x ≤ θ*δ/2 := by
    have hb := (le_div_iff₀ (by positivity : 0 < 2 * profile c x)).mp
      (min_le_right 1 (δ / (2 * profile c x)))
    linarith only [mul_le_mul_of_nonneg_left hb ht.le]
  have htδ := mul_pos ht hd
  have h₁ : (exp θ - 1) * profile c x - θ * (profile c x + δ) < -(θ*δ/4) := by
    have he := (abs_le.mp (abs_exp_sub_one_sub_id_le hs)).2
    linarith only [mul_le_mul_of_nonneg_right he hp.le,hq,htδ]
  have h₂ : (exp (-θ) - 1) * profile c x + θ * (profile c x - δ) < -(θ*δ/4) := by
    have he := (abs_le.mp (abs_exp_sub_one_sub_id_le (show |-θ| ≤ 1 by rwa [abs_neg]))).2
    linarith only [mul_le_mul_of_nonneg_right he hp.le,hq,htδ]
  have hl := profile_cut_limit c hx
  have hu := ((hl.const_mul (exp θ - 1)).sub_const (θ * (profile c x + δ))).eventually_lt_const h₁
  have hd' := ((hl.const_mul (exp (-θ) - 1)).add_const (θ * (profile c x - δ))).eventually_lt_const h₂
  exact ⟨θ,θ*δ/4,ht,by positivity,(hu.and hd').mono fun _ h => ⟨h.1.le,h.2.le⟩⟩

end QGCT.NameGrowth
