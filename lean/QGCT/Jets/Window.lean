module

public import QGCT.Jets.Atoms

/-!
# An elementary frequency filter

On nonnegative frequencies the filter is bounded by one.
The desired atom is selected by taking successively higher
powers of a quadratic in the one-step heat multiplier.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology Classical

namespace QGCT.Jets

open Real

def window (t : ℝ) (n m : ℕ) (x : ℝ) :=
  (1 - (exp (-x) - exp (-t))^2)^n * exp (-x)^m

variable {p g : ℕ → ℝ} {A : Axis} {x t : ℝ}

theorem heat_range (hx : 0 ≤ x) : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)

theorem heat_bound (ht : 0 ≤ t) (hx : 0 ≤ x) :
    0 ≤ 1 - (exp (-x) - exp (-t))^2 := by
  have hh : |exp (-x) - exp (-t)| ≤ 1 := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [heat_range hx,heat_range ht,exp_pos (-x),exp_pos (-t)]
  nlinarith [sq_abs (exp (-x)-exp (-t)),abs_nonneg (exp (-x)-exp (-t))]

theorem window_test (ht : 0 ≤ t) (n m : ℕ) : Test (window t n m) := by
  intro x hx
  have hb := heat_bound ht hx
  have hp := (exp_pos (-x)).le
  rw [window,Real.norm_of_nonneg (mul_nonneg (pow_nonneg hb _) (pow_nonneg hp _))]
  exact (mul_le_of_le_one_right (pow_nonneg hb _) (pow_le_one₀ hp (heat_range hx))).trans
    (pow_le_one₀ hb (sub_le_self _ (sq_nonneg _)))

theorem window_limit (ht : 0 ≤ t) (hx : 0 ≤ x) (m : ℕ) :
    Tendsto (fun n => window t n m x) atTop (𝓝 (exp (-t)^m * spike t x)) := by
  by_cases he : x = t
  · simp [window,he,spike]
  have hn : exp (-x) - exp (-t) ≠ 0 := sub_ne_zero.mpr
    fun hh => he (neg_injective (exp_injective hh))
  have hc := tendsto_pow_atTop_nhds_zero_of_lt_one (heat_bound ht hx)
    (sub_lt_self _ (sq_pos_of_ne_zero hn))
  simpa only [window,spike,ite_eq_right he,zero_mul,mul_zero] using hc.mul_const (exp (-x)^m)

theorem window_rec (t x : ℝ) (n m : ℕ) :
    window t (n+1) m x = (1-exp (-t)^2) * window t n m x +
      (2*exp (-t)) * window t n (m+1) x + (-1) * window t n (m+2) x := by
  unfold window
  ring

theorem Law.run_window (h : Law p g) (A : Axis) (ht : 0 ≤ t) (w : List ℕ) (hx : 0 ≤ x) (n m : ℕ) :
    run p g A w x (window t (n+1) m) =
      (1-exp (-t)^2) * run p g A w x (window t n m) +
      (2*exp (-t)) * run p g A w x (window t n (m+1)) +
      (-1) * run p g A w x (window t n (m+2)) := by
  induction w generalizing x with
  | nil => exact window_rec _ _ _ _
  | cons r w ih =>
    have hs := fun m => (h.summable A r w hx (window_test ht n m)).hasSum
    have hs' := (((hs m).mul_left (1-exp (-t)^2)).add
      ((hs (m+1)).mul_left (2*exp (-t)))).add ((hs (m+2)).mul_left (-1))
    simp only [run_cons]
    symm
    refine (HasSum.tsum_eq (hs'.congr_fun ?_)).symm
    intro j
    rw [ih (add_nonneg hx (A.lo j))]
    ring

end QGCT.Jets
