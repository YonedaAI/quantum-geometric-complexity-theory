module

public import QGCT.Response.Diffuse

/-!
# Normalized profiles and positive intensity
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open QGCT.Uniform QGCT.Uniform.Level Finset Filter
open scoped Topology Classical ENNReal

namespace QGCT.Response

def partition (r : ℝ) := intensity (fun _ => 1) r
def occupation (r : ℝ) (i : ℕ) := ‖term (fun _ => 1) i r‖^2 / partition r

theorem escapes : Tendsto partition (𝓝[<] 1) atTop := by
  apply diverges (fun _ => by simp)
  simp [summable_const_iff]

theorem each_escapes (i : ℕ) : Tendsto (fun r => occupation r i) (𝓝[<] 1) (𝓝 0) := by
  have hc : Continuous (fun r : ℝ => ‖term (fun _ => 1) i r‖^2) := by
    unfold term
    fun_prop
  exact hc.continuousAt.continuousWithinAt.tendsto.div_atTop escapes

theorem occupation_nonneg (r : ℝ) (i : ℕ) : 0 ≤ occupation r i :=
  div_nonneg (sq_nonneg _) (tsum_nonneg (fun _ => sq_nonneg _))

theorem occupation_le : ∀ᶠ r in 𝓝[<] (1:ℝ), ∀ i : ℕ, occupation r i ≤ 1/((i:ℝ)+1) := by
  filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (by norm_num : (0:ℝ) < 1)),escapes.eventually (eventually_gt_atTop 0)]
    with r h₁ h₀ hp
  have h : 0 < r := h₀
  apply decreasing_bound
  · intro i j hij
    unfold occupation
    apply div_le_div_of_nonneg_right _ hp.le
    apply pow_le_pow_left₀ (norm_nonneg _)
    simp only [term,one_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
    exact pow_le_pow_of_le_one h.le (le_of_lt (show r < 1 from h₁)) (increasing.monotone hij)
  intro s
  unfold occupation
  rw [← sum_div,div_le_iff₀ hp,one_mul]
  exact intensity_dominates (a := fun _ => 1) (fun _ => by simp) s h.le h₁

variable {a : ℕ → ℂ}

theorem Harmonic.average {X : Type*} {l : Filter X} (h : Harmonic a)
    (ha : ∀ i, ‖a i‖ ≤ 1) {p : X → ℕ → ℝ} (hp : ∀ n, Tendsto (fun x => p x n) l (𝓝 0))
    (hd : ∀ᶠ x in l, ∀ n, 0 ≤ p x n ∧ p x n ≤ 1/((n:ℝ)+1)) :
    Tendsto (fun x => ∑' n, ‖a n‖^2 * p x n) l (𝓝 0) := by
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun x n => ‖a n‖^2 * p x n) (g := fun _ => (0:ℝ)) h
    (fun n => by simpa using (hp n).const_mul (‖a n‖^2)) (by
      filter_upwards [hd] with x hx
      intro n
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (hx n).1),← mul_one_div]
      exact mul_le_mul (pow_le_of_le_one (norm_nonneg _) (ha n) (by decide : 2 ≠ 0))
        (hx n).2 (hx n).1 (norm_nonneg _))
  simpa using ht

theorem normalized_average (a : ℕ → ℂ) (r : ℝ) :
    intensity a r / partition r = ∑' n, ‖a n‖^2 * occupation r n := by
  rw [intensity,← tsum_div_const]
  apply tsum_congr
  intro n
  rw [term,occupation,term,one_mul,norm_mul,mul_pow,mul_div_assoc]

theorem Harmonic.normalized (h : Harmonic a) (ha : ∀ n, ‖a n‖ ≤ 1) :
    Tendsto (fun r => intensity a r / partition r) (𝓝[<] 1) (𝓝 0) := by
  simp_rw [normalized_average]
  exact h.average ha each_escapes
    (occupation_le.mono fun r hr n => ⟨occupation_nonneg _ _,hr n⟩)

variable {e : Pairs} (he : Preserves e) {z : ℂ} (hz : ‖z‖ < 1)

theorem ket_sq (b : Bool) : ‖ket hz he b‖^2 = partition ‖z‖ := by
  have ht : ‖ket hz he b‖^2 = ∑' x, ‖ket hz he b x‖^2 := by
    simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (ket hz he b)
  rw [ht,← (port_injective e b).tsum_eq]
  · unfold partition intensity
    refine tsum_congr fun i => ?_
    change ‖amplitude e b z (e (i,b))‖^2 = _
    simp [on_port he b,term,norm_pow]
  intro x hx
  by_contra hn
  apply hx
  change ‖amplitude e b z x‖^2 = 0
  simp [off_port b hn]

end QGCT.Response
