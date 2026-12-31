module

public import QGCT.Response.Power
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Holomorphic response and local bounds for all finite sections

The infinite series is only used on its domain of convergence.
Local uniform bounds there control the coefficient mass of any
finite section via the triangular time window.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Metric
open scoped Topology

namespace QGCT.Response

def term (a : ℕ → ℂ) (i : ℕ) (z : ℂ) := a i * z^energy i
def signal (a : ℕ → ℂ) (z : ℂ) := ∑' i : ℕ, term a i z
def damp (a : ℕ → ℂ) (z : ℂ) (i : ℕ) := term a i z

variable {a : ℕ → ℂ} (ha : ∀ i, ‖a i‖ ≤ 1) {z : ℂ} {r : ℝ}

theorem phase_power (n : ℕ) (t : ℝ) : phase 1 t ^ n = phase n t := by
  simp only [phase,one_mul,Complex.ofReal_mul,Complex.ofReal_natCast,← Complex.exp_natCast_mul,
    mul_assoc]

theorem finite_signal (s : Finset ℕ) (a : ℕ → ℂ) (z : ℂ) (t : ℝ) :
    pulse s (damp a z) t = ∑ i ∈ s, term a i (z * phase 1 t) := by
  simp only [pulse,damp,term,mul_pow,phase_power,mul_assoc]

include ha in
theorem term_bound (i : ℕ) (hz : ‖z‖ ≤ r) (hr : r ≤ 1) :
    ‖term a i z‖ ≤ r^i := by
  have h₀ := (norm_nonneg z).trans hz
  rw [term,norm_mul,norm_pow]
  calc
    _ ≤ 1 * r^(energy i) := mul_le_mul (ha _) (pow_le_pow_left₀ (norm_nonneg _) hz _)
      (by positivity) (by norm_num)
    _ ≤ _ := by
      rw [one_mul]
      exact pow_le_pow_of_le_one h₀ hr (Nat.le_succ i |>.trans (energy_ge i))

include ha in
theorem inside (hz : ‖z‖ < 1) : Summable (fun i => term a i z) :=
  .of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz)
    (fun i => term_bound ha i le_rfl hz.le)

include ha in
theorem holomorphic : DifferentiableOn ℂ (signal a) (ball 0 1) := by
  intro w hw
  obtain ⟨r,hw',hr⟩ := exists_between (show ‖w‖ < 1 by simpa using hw)
  have h : DifferentiableOn ℂ (signal a) (ball 0 r) := by
    apply Complex.differentiableOn_tsum_of_summable_norm (F := term a)
      (summable_geometric_of_lt_one ((norm_nonneg _).trans hw'.le) hr) _ isOpen_ball
    · exact fun i z hz => term_bound ha i (by simpa using (mem_ball.mp hz).le) hr.le
    intro i
    unfold term
    fun_prop
  exact (h.differentiableAt (isOpen_ball.mem_nhds (by simpa))).differentiableWithinAt

include ha in
theorem uniform_arc (hz : ‖z‖ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : Finset ℕ in atTop, ∀ t : ℝ,
      dist (signal a (z * phase 1 t)) (pulse s (damp a z) t) < ε := by
  have hu := tendstoUniformlyOn_tsum (f := term a) (s := closedBall 0 ‖z‖)
    (summable_geometric_of_lt_one (norm_nonneg z) hz)
    (fun i w hw => term_bound ha i (by simpa using hw) hz.le)
  filter_upwards [tendstoUniformlyOn_iff.mp hu ε hε] with s hs
  intro t
  rw [finite_signal]
  exact hs _ (by simp)

include ha in
theorem arc_mass (hz : ‖z‖ < 1) {h B : ℝ} (hh : 0 ≤ h)
    (hb : ∀ t ∈ Set.Icc 0 (2*h), ‖signal a (z * phase 1 t)‖ ≤ B)
    (s : Finset ℕ) : mass s (damp a z) * h^2 ≤ B^2*h^2 + 8 := by
  have hu (ε : ℝ) (hε : 0 < ε) :
      mass s (damp a z) * h^2 ≤ (B+ε)^2*h^2 + 8 := by
    obtain ⟨u,hs,hu⟩ := ((eventually_ge_atTop s).and (uniform_arc ha hz hε)).exists
    have hm : mass s (damp a z) ≤ mass u (damp a z) :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
    refine (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans (sector_bound ?_ _ hh ?_)
    · intro i
      exact (term_bound ha i le_rfl hz.le).trans (pow_le_one₀ (norm_nonneg _) hz.le)
    intro t ht
    have he := norm_le_norm_add_norm_sub' (pulse u (damp a z) t) (signal a (z * phase 1 t))
    have ht' := hu t
    rw [dist_comm,dist_eq_norm] at ht'
    linarith only [he,hb t ht,ht']
  have hl : Tendsto (fun ε : ℝ => (B+ε)^2*h^2 + 8) (𝓝[>] 0) (𝓝 (B^2*h^2 + 8)) := by
    simpa using (show ContinuousAt (fun ε : ℝ => (B+ε)^2*h^2 + 8) 0 by fun_prop).continuousWithinAt
      (s := Set.Ioi 0) |>.tendsto
  exact ge_of_tendsto hl (eventually_mem_nhdsWithin.mono (fun ε hε => hu ε hε))

end QGCT.Response
