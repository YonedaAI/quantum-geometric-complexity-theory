module

public import QGCT.Intersection.Ray

/-!
# A three-overlap determinant test
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Intersection

variable {X I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u v w : H}

/-- Product of the two spectral slacks on the two-dimensional input pencil. -/
def minor (a b g d : ℝ) :=
  g^2*(1-a^2)*(1-b^2) - d^2*(1+g^2-2*g*a*b) + d^4

theorem minor_symm (a b g d : ℝ) : minor a b g d = minor b a g d := by
  unfold minor
  ring

theorem two_slacks {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : z^2 ≤ x*y)
    (u v : ℝ) : 0 ≤ u^2*x + 2*u*v*z + v^2*y := by
  have hsq : (2*u*v*z)^2 ≤ (u^2*x+v^2*y)^2 := by
    linear_combination 4*u^2*v^2*h + sq_nonneg (u^2*x-v^2*y)
  have hp : 0 ≤ u^2*x+v^2*y := by positivity
  have hle : -(2*u*v*z) ≤ u^2*x+v^2*y := by
    by_contra! h'
    nlinarith only [hsq,h',hp]
  linarith only [hle]

set_option maxHeartbeats 800000 in
theorem minor_algebra {a b g d p q X : ℝ}
    (hh : 0 < d^2+b^2-1) (hb : b^2 ≤ 1) (hf : 0 ≤ minor a b g d)
    (hx : p^2 ≤ X)
    (hc : (q-b*p)^2 ≤ (1-b^2)*(X-p^2)) :
    q^2 - 2*g*a*p*q + g^2*p^2 ≤ d^2*X := by
  have h₁ := two_slacks (sub_nonneg.mpr hb) (sub_nonneg.mpr hx) hc
    ((g*a-b)*p) (d^2+b^2-1)
  apply le_of_mul_le_mul_left _ hh
  unfold minor at hf
  linear_combination (p^2)*hf + h₁ + (d^2+b^2-1)*hc

theorem minor_test (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    {a b g d : ℝ} (huv : inner ℝ u v = g) (huw : inner ℝ u w = a)
    (hvw : inner ℝ v w = b) (hh : 0 < d^2+b^2-1) (hf : 0 ≤ minor a b g d)
    (x : H) : ‖ray w x - ray u (ray v x)‖^2 ≤ d^2*‖x‖^2 := by
  have hc := bessel hv hw x
  rw [hvw] at hc
  have he (z : H) : inner ℝ v z ^ 2 ≤ ‖z‖^2 := by
    rw [← ray_sq hv]
    exact pow_le_pow_left₀ (norm_nonneg _) (Angles.contract (ray_proj hv) _) 2
  have hb := he w
  rw [hw,hvw,one_pow] at hb
  have h := minor_algebra hh hb hf (he x) hc
  rw [norm_sub_sq_real, ray_sq hw, ray_sq hu]
  simp only [ray_apply, real_inner_smul_right, real_inner_smul_left,
    huv, real_inner_comm u w, huw]
  linarith only [h]
end QGCT.Intersection
