module

public import QGCT.Intersection.Petals

/-!
# An exact model for the singleton and top projection tests
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Intersection

variable {X I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u v w : H}

namespace Petals
variable [Fintype I] [Nonempty I] {d : ℝ} (V : Array I H d)

theorem ray_rank (hu : ‖u‖ = 1) : finrank ℝ (LinearMap.range (ray u)) = 1 := by
  have he : ray u = line ℝ u := by ext1 x; rw [ray_apply,line_apply]
  rw [he,line_rank hu]

omit [Fintype I] [Nonempty I] in
theorem pair_error (hd : 0 ≤ d) {i j : I} (h : i ≠ j) (x : H) :
    ‖ray (V.vec i) (ray (V.vec j) x)‖ ≤ d*‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [ray_sq (V.unit i),ray_apply,real_inner_smul_right,V.angle h,mul_pow,mul_pow,
    ← ray_sq (V.unit j),mul_comm (‖_‖^2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (Angles.contract (ray_proj (V.unit j)) x) 2) (sq_nonneg _)

theorem nested (hd : 0 ≤ d) (h : Fintype.card I*(1-d^2) ≤ row I d)
    (i : I) : 1 - inner ℝ (V.vec i) (axis V)^2 ≤ d^2 := by
  have hi : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos (α:=I)
  apply le_of_mul_le_mul_left _ hi
  linarith only [axis_angle V hd i,h]

theorem after (hd : 0 ≤ d) (h : Fintype.card I*(1-d^2) ≤ row I d)
    (i : I) (x : H) :
    ‖ray (V.vec i) x - ray (axis V) (ray (V.vec i) x)‖ ≤ d*‖x‖ := by
  have hp := ray_proj (V.unit i)
  have ht := axis_unit V hd
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [eq_sub_of_add_eq (Angles.pythagoras (ray_proj ht) _),ray_sq ht,ray_sq (V.unit i),
    ray_apply,real_inner_smul_right,real_inner_comm (V.vec i) (axis V),mul_pow,
    mul_pow,mul_comm (inner ℝ (V.vec i) x ^ 2),← one_sub_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (nested V hd h i) (sq_nonneg _)) ?_
  rw [← ray_sq (V.unit i)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (Angles.contract hp x) 2) (sq_nonneg _)

theorem before (hd : 0 ≤ d) (h : Fintype.card I*(1-d^2) ≤ row I d)
    (i : I) (x : H) :
    ‖ray (V.vec i) x - ray (V.vec i) (ray (axis V) x)‖ ≤ d*‖x‖ := by
  have ht := axis_unit V hd
  have hc := bessel ht (V.unit i) x
  have hn := nested V hd h i
  rw [real_inner_comm (V.vec i) (axis V)] at hc
  have hp : 0 ≤ ‖x‖^2 - inner ℝ (axis V) x ^ 2 := by
    rw [← ray_sq ht,sub_nonneg]
    exact pow_le_pow_left₀ (norm_nonneg _) (Angles.contract (ray_proj ht) _) 2
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,← map_sub,ray_sq (V.unit i),inner_sub_right,ray_apply,
    real_inner_smul_right,mul_comm (inner ℝ (axis V) x)]
  exact hc.trans ((mul_le_mul_of_nonneg_right hn hp).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)))

end Petals
end QGCT.Intersection
