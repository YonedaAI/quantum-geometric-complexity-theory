module

public import QGCT.Intersection.DiagonalMinor

/-!
# Positivity on the incidence overlap region
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Intersection

variable {X I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u v w : H}

variable {d a b g x y : ℝ}

theorem lower_edge (hd : 71/100 ≤ d) (hs : d ≤ sharp) (hx : bar d ≤ x) :
    0 ≤ minor x x d d := by
  have h₁ : 0 ≤ x^2+2*d-2 := by
    unfold bar at hx
    have hl : 0 ≤ x-sharp := by linarith
    have ht := mul_nonneg hl (show 0 ≤ x+sharp-1 by linarith)
    nlinarith only [ht,hx,hs,sharp_eq]
  unfold minor
  linear_combination d^2*x^2*h₁

theorem equal_minor (hd : 71/100 ≤ d) (hs : d ≤ sharp)
    (hx : bar d ≤ x) (hx' : x ≤ 1) (hg : d ≤ g) (hg' : g ≤ x) :
    0 ≤ minor x x g d := by
  have hl := lower_edge hd hs hx
  rcases (hg.trans hg').eq_or_lt with he|he
  · rwa [show g = d by linarith]
  have hc : 0 ≤ d^2-(1-x^2)^2 := by
    have h1 : 1-x^2 ≤ d := by nlinarith
    have h2 : -d ≤ 1-x^2 := by nlinarith
    exact sub_nonneg.mpr (sq_le_sq' h2 h1)
  have hu := diagonal_nonneg hd hs hx
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  unfold minor at hu hl ⊢
  linear_combination (x-g)*hl + (g-d)*hu + (x-d)*(x-g)*(g-d)*hc

theorem increase_minor (hd : 71/100 ≤ d) (hg : d ≤ g) (hb : g ≤ b)
    (hb' : b ≤ 1) (h : x ≤ y) (hu : y ≤ 1) :
    minor x b g d ≤ minor y b g d := by
  have hp : 0 ≤ g := by linarith
  have h₀ : 0 ≤ 1-b^2 := by nlinarith
  have h₁ : g*(x+y) ≤ 2*b := by nlinarith
  have h₂ : 1-b^2 ≤ d^2 := by nlinarith
  have hb₀ : 0 ≤ b := by linarith
  have h₃ : g*(x+y)*(1-b^2) ≤ 2*b*d^2 :=
    (mul_le_mul_of_nonneg_right h₁ h₀).trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  unfold minor
  linear_combination g*(y-x)*h₃

theorem minor_nonneg (hd : 71/100 ≤ d) (hs : d ≤ sharp)
    (ha : bar d ≤ a) (ha' : a ≤ 1) (hb : bar d ≤ b) (hb' : b ≤ 1)
    (hg : d ≤ g) (hga : g ≤ a) (hgb : g ≤ b) :
    0 ≤ minor a b g d := by
  rcases le_total a b with hl|hl
  · rw [minor_symm]
    exact (equal_minor hd hs ha ha' hg hga).trans (increase_minor hd hg hga ha' hl hb')
  exact (equal_minor hd hs hb hb' hg hgb).trans (increase_minor hd hg hgb hb' hl ha')

theorem incidence_test (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hd : 71/100 ≤ d) (hs : d ≤ sharp) (ha : bar d ≤ inner ℝ u w)
    (hb : bar d ≤ inner ℝ v w) (hg : d ≤ inner ℝ u v)
    (hga : inner ℝ u v ≤ inner ℝ u w) (hgb : inner ℝ u v ≤ inner ℝ v w)
    (z : H) : ‖ray w z - ray u (ray v z)‖ ≤ d*‖z‖ := by
  have hm : 0 ≤ d := by linarith
  have up {e : H} (he : ‖e‖ = 1) : inner ℝ e w ≤ 1 := by
    simpa [he,hw] using real_inner_le_norm e w
  have hf := minor_nonneg hd hs ha (up hu) hb (up hv) hg hga hgb
  have hh : 0 < d^2+(inner ℝ v w)^2-1 := by nlinarith [(bar_ge hs).trans hb]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  exact minor_test hu hv hw rfl rfl rfl hh hf z
end QGCT.Intersection
