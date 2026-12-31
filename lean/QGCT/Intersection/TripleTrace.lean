module

public import QGCT.Intersection.Interference

/-!
# Sharp linear trace inequality for a common intersection
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Intersection

open Contextual

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {P Q D M S : End 𝕜 H} {δ η : ℝ}

theorem triple_scalar {x y z q t E : ℝ}
    (he : E = z - 2*sharp*q + sharp^2*t) (hn : 0 ≤ E)
    (hf : 4*(1-sharp)*x - (2-3*sharp/2)*y + z - q ≤ 0)
    (hc : sharp^2*y - sharp^4*x - z + 2*sharp*
      (4*(1-sharp)*x - (2-3*sharp/2)*y + z - q) ≤ E) :
    5*sharp^2*x ≤ 2*y+t := by
  have hs := sharp_pos
  have hu := sharp_lt
  have hx : 0 ≤ 2*sharp-1 := by linarith [sharp_bounds.1]
  have hy : 0 ≤ 2-2*sharp := by linarith
  apply le_of_mul_le_mul_left _ (pow_pos hs 2)
  linear_combination (2*sharp-1)*hc + (2-2*sharp)*hn + (2-2*sharp)*2*sharp*hf +
    he + ((2*sharp^3+4*sharp)*x-2*sharp*y)*sharp_eq

theorem triple_trace [FiniteDimensional 𝕜 H]
    (hp : P.IsSymmetricProjection) (hq : Q.IsSymmetricProjection)
    (hd : D.IsSymmetricProjection)
    (h : ∀ x : H, ‖D x - P (Q x)‖ ≤ sharp*‖x‖)
    (h' : ∀ x : H, ‖D x - Q (P x)‖ ≤ sharp*‖x‖) :
    5*sharp^2*tr D ≤ 2*(tr (P*D)+tr (Q*D)) + tr (P*Q) := by
  have hf := test_trace hp hq hd sharp_pos.le (le_refl 0) (by simpa using h)
  rw [mul_zero, zero_mul] at hf
  exact triple_scalar (part_energy hp hq hd) (hs2_nonneg _) hf (compression hp hq hd h h')

theorem overlap_five {X : Type*} [FiniteDimensional 𝕜 H] (L : ProjectiveLift X 𝕜 H δ)
    (hδ : δ ≤ sharp) {A B U : Set X} (h : A ∩ B = U) :
    5*sharp^2*tr (L.obs U) ≤
    2*(tr (L.obs A * L.obs U)+tr (L.obs B * L.obs U)) + tr (L.obs A * L.obs B) := by
  have hd (Y Z : Set X) (x : H) := (L.defect Y Z x).trans
    (mul_le_mul_of_nonneg_right hδ (norm_nonneg x))
  refine triple_trace (L.project A) (L.project B) (L.project U) ?_ ?_
  · rw [← h]
    exact hd A B
  · rw [← h,Set.inter_comm]
    exact hd B A
end QGCT.Intersection
