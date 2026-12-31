module

public import QGCT.Response.Boundary

/-!
# Entire responses on the fast-decay side
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Metric
open scoped Topology

namespace QGCT.Response

/-- A bound on the energy-th roots on a cofinite tail. -/
def Fast (a : ℕ → ℂ) :=
  ∀ b : ℝ, 0 < b → ∀ᶠ i in atTop, ‖a i‖ ≤ b^energy i

variable {a : ℕ → ℂ} (ha : Fast a)

include ha in
theorem Fast.bound {r : ℝ} (hr : 0 < r) :
    Summable (fun i => ‖a i‖ * r^energy i) := by
  apply Summable.of_norm_bounded_eventually (summable_geometric_of_lt_one
    (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [ha (1/2/r) (by positivity)] with i hi
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (1/2/r)^energy i * r^energy i := mul_le_mul_of_nonneg_right hi (by positivity)
    _ = (1/2)^energy i := by rw [← mul_pow,div_mul_cancel₀ _ hr.ne']
    _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num)
      ((Nat.le_succ i).trans (energy_ge i))

theorem term_norm_le {r : ℝ} (i : ℕ) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖term a i z‖ ≤ ‖a i‖ * r^energy i := by
  rw [term,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (norm_nonneg _)

include ha in
theorem Fast.absolute (z : ℂ) : Summable (fun i => term a i z) :=
  .of_norm_bounded (ha.bound (show 0 < ‖z‖+1 by positivity))
    (fun i => term_norm_le i (by linarith))

include ha in
theorem Fast.entire : Differentiable ℂ (signal a) := by
  intro z
  let r := ‖z‖+1
  have h : DifferentiableOn ℂ (signal a) (ball 0 r) := by
    apply Complex.differentiableOn_tsum_of_summable_norm (F := term a)
      (ha.bound (show 0 < r by unfold r; positivity)) _ isOpen_ball
    · exact fun i w hw => term_norm_le i (by simpa using (mem_ball.mp hw).le)
    intro i
    unfold term
    fun_prop
  exact h.differentiableAt (isOpen_ball.mem_nhds (by simp [r]))

theorem nonsummable {c : ℝ} (hc : 0 < c) (h : ∃ᶠ n in atTop, c ≤ ‖a n‖) :
    ¬Summable (fun n => ‖a n‖^2) := by
  intro hs
  obtain ⟨n,hn,h'⟩ := (h.and_eventually
    (hs.tendsto_atTop_zero.eventually (gt_mem_nhds (by positivity : 0 < c^2)))).exists
  exact (not_lt.mpr (pow_le_pow_left₀ hc.le hn 2)) h'

end QGCT.Response
