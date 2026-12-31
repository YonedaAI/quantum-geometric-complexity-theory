module

public import QGCT.Response.Amplitude

/-!
# Positive real-axis measurement

The squared Hilbert norm gives a nonnegative series. There is no
cancellation, even in the limit from below on the real axis.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open QGCT.Uniform QGCT.Uniform.Level Filter
open scoped Topology Classical ENNReal

namespace QGCT.Response

def intensity (a : ℕ → ℂ) (r : ℝ) := ∑' i, ‖term a i r‖^2

theorem weighted {e : Pairs} (he : Preserves e) (v : Reading) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖(noClick v).commutator e (ket hz he true)‖^2 = intensity (contrast v e) ‖z‖ := by
  let u := (noClick v).commutator e (ket hz he true)
  have hu (x : Word) (hx : x ∉ Set.range (fun n => e (n,false))) : u x = 0 := by
    have h : swap e x ∉ Set.range (fun n => e (n,true)) := by
      rintro ⟨n,hn⟩
      apply hx
      exact ⟨n,by simpa using congrArg (swap e) hn⟩
    unfold u
    rw [Reading.at_word]
    change _ * amplitude e true z _ = 0
    rw [off_port _ h,mul_zero]
  have hp : ‖u‖^2 = ∑' x, ‖u x‖^2 := by
    simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u
  change ‖u‖^2 = _
  rw [hp,← (port_injective e false).tsum_eq]
  · unfold intensity
    refine tsum_congr fun i => ?_
    unfold u
    rw [Reading.at_word,swap_apply]
    change ‖((_ - _:ℝ):ℂ) * amplitude e true z (e (i,true))‖^2 = _
    rw [on_port he]
    simp only [term,contrast,quietMass,noClick,he i true,he i false,energy,Bool.not_false,
      norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)]
  intro x hx
  by_contra hn
  exact hx (by simp [hu x hn])

variable {a : ℕ → ℂ} (ha : ∀ i, ‖a i‖ ≤ 1) {r : ℝ}

include ha in
theorem summable_sq (hr : 0 ≤ r) (hr' : r < 1) :
    Summable (fun i => ‖term a i r‖^2) := by
  have hz : ‖(r:ℂ)‖ ≤ r := by simp [abs_of_nonneg hr]
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
    (summable_geometric_of_lt_one hr hr')
  intro i
  have ht := term_bound ha i hz hr'.le
  exact (pow_le_of_le_one (norm_nonneg _) (ht.trans (pow_le_one₀ hr hr'.le))
    (by decide : 2 ≠ 0)).trans ht

include ha in
theorem intensity_dominates (s : Finset ℕ) (hr : 0 ≤ r) (hr' : r < 1) :
    mass s (damp a r) ≤ intensity a r :=
  (summable_sq ha hr hr').sum_le_tsum s (fun _ _ => sq_nonneg _)

theorem intensity_lower {B : ℝ} (h : ∃ s, B < mass s a) :
    ∃ s, ∀ᶠ (r : ℝ) in 𝓝[<] 1, B < mass s (damp a r) := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s,((mass_continuous s a).continuousAt (x := 1)).continuousWithinAt.tendsto.eventually
    (lt_mem_nhds (by simpa [mass,damp,term] using hs))⟩

include ha in
theorem diverges (hn : ¬Summable (fun n => ‖a n‖^2)) :
    Tendsto (intensity a) (𝓝[<] 1) atTop := by
  refine tendsto_atTop.mpr fun B => ?_
  have h : ∃ s, B < mass s a := by
    by_contra! h
    exact hn (summable_of_sum_le (fun _ => sq_nonneg _) h)
  obtain ⟨s,hs⟩ := intensity_lower h
  filter_upwards [hs,eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (by norm_num : (0:ℝ) < 1))] with r hr h₀ h₁
  exact hr.le.trans (intensity_dominates ha s (le_of_lt h₁) h₀)

include ha in
theorem converges (hs : Summable (fun n => ‖a n‖^2)) :
    Tendsto (intensity a) (𝓝[<] 1) (𝓝 (∑' n, ‖a n‖^2)) := by
  rw [tendsto_order]
  constructor
  · intro B hb
    obtain ⟨s,hs'⟩ := intensity_lower (a := a)
      (hs.hasSum.eventually (lt_mem_nhds hb)).exists
    filter_upwards [hs',eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (by norm_num : (0:ℝ) < 1))] with r hr h₀ h₁
    exact hr.trans_le (intensity_dominates ha s (le_of_lt h₁) h₀)
  intro B hb
  filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (by norm_num : (0:ℝ) < 1))] with r h₀ h₁
  refine lt_of_le_of_lt ((summable_sq ha (le_of_lt h₁) h₀).tsum_le_tsum ?_ hs) hb
  intro i
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (term_norm_le (a := a) i (z := (r:ℂ)) (r := 1)
    (by simpa [Real.norm_eq_abs,abs_of_pos (show 0 < r from h₁)] using
      (le_of_lt (show r < 1 from h₀)))).trans (by simp)

end QGCT.Response
