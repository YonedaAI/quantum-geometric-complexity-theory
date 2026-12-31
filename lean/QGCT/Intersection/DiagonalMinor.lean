module

public import QGCT.Intersection.Determinant

/-!
# Uniform growth of the diagonal overlap determinant
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Intersection

variable {X I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u v w : H}

variable {d x y : ℝ}

theorem sharp_bounds : 73/100 < sharp ∧ sharp < 3/4 := by
  constructor <;> nlinarith [sharp_pos,sharp_eq]

theorem diagonal_growth (hd : 71/100 ≤ d) (hx : d ≤ x) (hy : d ≤ y) :
    1/5 ≤ (x+y)*(1-2*(x^2+y^2)+x^4+x^2*y^2+y^4-d^2)+2*d^2*(x^2+x*y+y^2) := by
  have hp : 0 < d := by linarith
  have h₁ : -1/3 ≤ 1-2*(x^2+y^2)+x^4+x^2*y^2+y^4 := by
    linear_combination 3/4 * sq_nonneg (x^2+y^2-4/3) + 1/4 * sq_nonneg (x^2-y^2)
  have h₂ : 3*d*(x+y) ≤ 2*(x^2+x*y+y^2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have h₃ : 1/5 ≤ -1/3 + d^2*(3*d-1) := by
    have h4 : 1/2 ≤ d^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h4 (show 0 ≤ 3*d-1 by linarith)]
  have h₄ : 1/5 ≤ (x+y)*(-1/3+d^2*(3*d-1)) := by
    nlinarith [show 1 ≤ x+y by linarith]
  have hxy : 0 ≤ x+y := by linarith
  linear_combination h₄ + (x+y)*h₁ + d^2*h₂

theorem diagonal_gain (hd : 71/100 ≤ d) (hx : d ≤ x) :
    minor d d d d + (x-d)/5 ≤ minor x x x d := by
  unfold minor
  linear_combination (x-d) * diagonal_growth hd hx le_rfl

theorem diagonal_start (hd : 71/100 ≤ d) (hs : d ≤ sharp) :
    -2*(sharp-d) ≤ minor d d d d := by
  have hp : 0 ≤ d := by linarith
  have hm := sharp_bounds.2
  have h₁ : 0 ≤ d^2+2*d-2 + 4*(sharp-d) := by
    nlinarith [sharp_eq,mul_nonneg (sub_nonneg.mpr hs)
      (show 0 ≤ 2-sharp-d by linarith)]
  have h₂ : d^4 ≤ 1/2 := by
    have he := pow_le_pow_left₀ hp (show d ≤ 3/4 by linarith) 4
    norm_num at he
    linarith
  unfold minor
  linear_combination d^4*h₁ + 4*(sharp-d)*h₂

def bar (d : ℝ) := d + 12*(sharp-d)

theorem bar_ge (hd : d ≤ sharp) : d ≤ bar d := by unfold bar; linarith

theorem diagonal_nonneg (hd : 71/100 ≤ d) (hs : d ≤ sharp) (hx : bar d ≤ x) :
    0 ≤ minor x x x d := by
  have h := diagonal_gain hd ((bar_ge hs).trans hx)
  unfold bar at hx
  linarith only [hx,hs,h,diagonal_start hd hs]
end QGCT.Intersection
