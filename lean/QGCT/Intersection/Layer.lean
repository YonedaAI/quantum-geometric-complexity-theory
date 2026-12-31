module

public import QGCT.Intersection.Ray

/-!
# Uniform defect bound on each layer of a rank function
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Module Finset

namespace QGCT.Intersection

variable {X I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u v w : H}

theorem pair_sq (hu : ‖u‖ = 1) (huv : inner ℝ u v = sharp) (x : H) :
    ‖ray u (ray v x)‖^2 = sharp^2 * (inner ℝ v x)^2 := by
  rw [ray_sq hu, ray_apply, real_inner_smul_right, huv]
  ring

theorem pair (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = sharp) (x : H) :
    ‖ray u (ray v x)‖^2 ≤ sharp^2 * ‖x‖^2 := by
  rw [pair_sq hu huv, ← ray_sq hv]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (Angles.contract (ray_proj hv) _) 2) (sq_nonneg _)

theorem compare_left (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = sharp) (x : H) :
    ‖ray u x - ray u (ray v x)‖^2 ≤ sharp^2 * ‖x‖^2 := by
  have hc := bessel hv hu x
  rw [real_inner_comm u v, huv] at hc
  rw [← map_sub, ray_sq hu, inner_sub_right, ray_apply, real_inner_smul_right, huv, mul_comm _ sharp]
  exact hc.trans ((mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _))
    (by nlinarith [sharp_pos,sharp_lt])).trans
      (mul_le_mul_of_nonneg_right sharp_sq (sq_nonneg _)))

theorem compare_right (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = sharp) (x : H) :
    ‖ray v x - ray u (ray v x)‖^2 ≤ sharp^2 * ‖x‖^2 := by
  rw [eq_sub_of_add_eq (Angles.pythagoras (ray_proj hu) _), pair_sq hu huv, ray_sq hv,
    ← one_sub_mul, ← ray_sq hv]
  refine (mul_le_mul_of_nonneg_right sharp_sq (sq_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (Angles.contract (ray_proj hv) _) 2) (sq_nonneg _)

structure Family (X H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  dir : Set X → H
  unit (A) : ‖dir A‖ = 1
  overlap {A B} : A ≠ B → inner ℝ (dir A) (dir B) = sharp

namespace Family

variable (f : Family X H) {r : Set X → ℕ}

def layer (r : Set X → ℕ) (A : Set X) (i : ℕ) : End ℝ H :=
  if i < r A then ray (f.dir A) else 0

theorem project (A : Set X) (i : ℕ) : (f.layer r A i).IsSymmetricProjection := by
  unfold layer
  split
  · exact ray_proj (f.unit A)
  · exact ⟨show (0 : End ℝ H) * 0 = 0 by simp, by intro x y; simp⟩

theorem defect (hr : Monotone r) (A B : Set X) (i : ℕ) (x : H) :
    ‖f.layer r (A ∩ B) i x - f.layer r A i (f.layer r B i x)‖^2 ≤ sharp^2 * ‖x‖^2 := by
  by_cases hab : A = B
  · subst B
    rw [Set.inter_self, Angles.fixed (f.project A i) (LinearMap.mem_range_self _ _)]
    simp
    positivity
  have h := f.overlap hab
  by_cases ha : i < r A
  · by_cases hb : i < r B
    · simp only [layer, ite_eq_left ha, ite_eq_left hb]
      split
      · by_cases he : A ∩ B = A
        · rw [he]
          exact compare_left (f.unit A) (f.unit B) h x
        by_cases hd : A ∩ B = B
        · rw [hd]
          exact compare_right (f.unit A) (f.unit B) h x
        exact triple (f.unit A) (f.unit B) (f.unit _) h (f.overlap (Ne.symm he))
          (f.overlap (Ne.symm hd)) x
      · simp only [LinearMap.zero_apply, zero_sub, norm_neg]
        exact pair (f.unit A) (f.unit B) h x
    · have hd : ¬ i < r (A ∩ B) := fun hi => hb (hi.trans_le (hr Set.inter_subset_right))
      simp [layer, hb, hd]
      positivity
  · have hd : ¬ i < r (A ∩ B) := fun hi => ha (hi.trans_le (hr Set.inter_subset_left))
    simp [layer, ha, hd]
    positivity

end Family
end QGCT.Intersection
