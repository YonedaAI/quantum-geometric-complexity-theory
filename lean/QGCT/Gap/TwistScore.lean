module

public import QGCT.Gap.TwistEstimate
public import Mathlib.Analysis.Real.Sqrt

/-!
# A dual charge for rounding a three-incidence packing

A selected item may pay into three saturated constraints.
An unselected item needs only one constraint containing
no selected item of smaller weight. The quadratic inequality
balancing the two cases has root 2 minus the square root of 3.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Priority

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {α β : Type} [DecidableEq α] [DecidableEq β]

def loss : ℝ := 2-Real.sqrt 3

theorem loss_eq : loss^2 - 4*loss + 1 = 0 := by
  unfold loss
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

theorem loss_pos : 0 < loss := by
  unfold loss
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

def score (x : ℝ) := max 0 ((x-loss)/x)

theorem score_pos (x : ℝ) : 0 ≤ score x := le_max_left _ _

variable {x y z : ℝ}

theorem small (hx : 0 ≤ x) (hl : x ≤ loss) : score x = 0 :=
  max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) hx)

theorem large (hx : loss < x) : score x = (x-loss)/x :=
  max_eq_right (div_nonneg (sub_nonneg.mpr hx.le) (loss_pos.trans hx).le)

theorem increasing (hx : 0 ≤ x) (h : x ≤ y) : score x ≤ score y := by
  rcases le_or_gt x loss with he | he
  · rw [small hx he]
    exact score_pos _
  rw [large he,large (he.trans_le h),
    div_le_div_iff₀ (loss_pos.trans he) ((loss_pos.trans he).trans_le h)]
  nlinarith [mul_le_mul_of_nonneg_left h loss_pos.le]

theorem unselected (hx : 0 ≤ x) (hz : score x ≤ z) : x-loss ≤ x*z := by
  rcases le_or_gt x loss with he | he
  · exact (sub_nonpos.mpr he).trans (mul_nonneg hx ((score_pos _).trans hz))
  rw [large he,div_le_iff₀ (loss_pos.trans he),mul_comm] at hz
  exact hz

theorem selected (hx : 0 ≤ x) (hu : x ≤ 1) (hz : z ≤ 3*score x) :
    x-loss ≤ 1 + (x-1)*z := by
  have he := mul_le_mul_of_nonpos_left hz (sub_nonpos.mpr hu)
  rcases le_or_gt x loss with h | h
  · rw [small hx h] at he
    linarith
  rw [large h] at he
  have hp := loss_pos.trans h
  have hb : x-loss ≤ 1+(x-1)*(3*((x-loss)/x)) := by
    field_simp
    nlinarith [sq_nonneg (2*x-1-loss),loss_eq]
  exact hb.trans (add_le_add le_rfl he)

end QGCT.Gap.Cover.Priority
