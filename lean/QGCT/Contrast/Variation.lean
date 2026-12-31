module

public import QGCT.Contrast.Mix

/-!
# Every extremal law exposes a linear functional at the exact factorization
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Contrast

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Factorization
variable {n : ℕ} [NeZero n] {t : ℝ} {w A : Board n}

def score (w A : Board n) := mean w fun i j => sign i j * A i j

theorem tangent (hw : Law w) (he : Extremal w t) (h0 : 0 < t) (h1 : t < 1)
    (ha : Budget A (width n)) : score w A ≤ 1 := by
  let r := (1-t)/(1+width n)
  have hp : 0 < 1 + width n := by linarith [width_pos n]
  have hr : 0 < r := div_pos (sub_pos.mpr h1) hp
  have hh : r ≤ 1 := (div_le_iff₀ hp).mpr (by linarith [width_pos n])
  have hrw : r*(1+width n) = 1-t := div_mul_cancel₀ _ hp.ne'
  let C := (1-r) • order n + r • A
  have hc : Budget C (width n) := blend (optimum n).1 ha hr.le hh
  have h := he _ (budget_scale h0.le hc)
  have hf (i j : Fin n) : sign i j * A i j ≤ width n := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_sign,one_mul]
    exact entry_bound ha i j
  have hx (i j : Fin n) : t * ((1-r)+r*(sign i j * A i j)) ≤ 1 := by
    have hle : (1-r)+r*(sign i j * A i j) ≤ 1+r*width n := by
      linarith [mul_le_mul_of_nonneg_left (hf i j) hr.le]
    have hu : t * (r*width n) ≤ r*width n :=
      mul_le_of_le_one_left (mul_pos hr (width_pos n)).le h1.le
    linarith [mul_le_mul_of_nonneg_left hle h0.le]
  have hg (i j : Fin n) :
      |order n i j - (t • C) i j| =
      1 - t*((1-r)+r*(sign i j * A i j)) := by
    have hsq : sign i j * sign i j = 1 := by simp [sign]; split <;> simp
    rw [← one_mul |order n i j - (t • C) i j|,←abs_sign i j,←abs_mul]
    simp only [C,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,order,Matrix.of_apply]
    rw [show sign i j * (sign i j - t * ((1-r)*sign i j + r*A i j)) =
          1 - t*((1-r)+r*(sign i j * A i j)) by
          linear_combination (1-t*(1-r)) * hsq]
    rw [abs_sign]
    exact abs_of_nonneg (sub_nonneg.mpr (hx i j))
  unfold l1 at h
  simp only [hg,mean_sub,mean_mul,mean_add,mean_const hw] at h
  unfold score
  apply le_of_mul_le_mul_left _ (mul_pos h0 hr)
  linarith only [h]
end QGCT.Contrast
