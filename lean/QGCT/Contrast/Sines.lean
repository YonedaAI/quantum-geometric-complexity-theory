module

public import QGCT.Contrast.Period

/-!
# Two finite trigonometric telescopes and the odd sine expansion
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Contrast

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Real
variable {n : ℕ} [NeZero n]

theorem sine_sum (n : ℕ) (x : ℝ) :
    (∑ k : Fin n, sin (mode k.val x)) * (2 * sin x) =
      1 - cos (2*(n:ℝ)*x) := by
  let f : ℕ → ℝ := fun i => cos (2*(i:ℝ)*x)
  have h (k : ℕ) : sin (mode k x) * (2 * sin x) = f k - f (k+1) := by
    rw [show f k = cos (mode k x - x) by unfold f mode; congr 1; ring,
        show f (k+1) = cos (mode k x + x) by unfold f mode; push_cast; congr 1; ring,
        cos_sub,cos_add]
    ring
  rw [Fin.sum_univ_eq_sum_range (fun k => sin (mode k x)),sum_mul]
  simp only [h,sum_range_sub']
  simp [f]

theorem cosine_sum (n : ℕ) (x : ℝ) :
    (∑ k : Fin n, cos (mode k.val x)) * (2 * sin x) =
      sin (2*(n:ℝ)*x) := by
  let f : ℕ → ℝ := fun i => sin (2*(i:ℝ)*x)
  have h (k : ℕ) : cos (mode k x) * (2 * sin x) = f (k+1) - f k := by
    rw [show f k = sin (mode k x - x) by unfold f mode; congr 1; ring,
        show f (k+1) = sin (mode k x + x) by unfold f mode; push_cast; congr 1; ring,
        sin_add,sin_sub]
    ring
  rw [Fin.sum_univ_eq_sum_range (fun k => cos (mode k x)),sum_mul]
  simp only [h,sum_range_sub]
  simp [f]

theorem half_odd (i j : Fin n) : cos (2*(n:ℝ)*θ i j) = -1 := by
  rw [show 2*(n:ℝ)*θ i j = (i.val:ℝ)*(2*π) - (j.val:ℝ)*(2*π) + π by
        unfold θ angle
        linear_combination 2*((i.val:ℝ)-j.val+1/2) * period n,
      cos_add_pi,cos_sub_nat_mul_two_pi]
  simp

theorem rotate_entry (i j : Fin n) :
    rot i j = (n:ℝ)⁻¹ * ∑ k : Fin n, sin (mode k.val (θ i j)) := by
  have h := sine_sum n (θ i j)
  rw [half_odd] at h
  have he : (∑ k : Fin n, sin (mode k.val (θ i j))) * sin (θ i j) = 1 := by linarith
  rw [rot,div_eq_iff (sin_ne i j),mul_assoc,he,mul_one]

theorem zero_cos (k : ℕ) (hp : 0 < k) (hk : k < n) :
    ∑ a : Fin n, cos (2*(k:ℝ)*node a) = 0 := by
  let x := (k:ℝ)*gap n
  have hx : 0 < sin x := step_bound (by exact_mod_cast hp) (by exact_mod_cast hk)
  have h := cosine_sum n x
  rw [show 2*(n:ℝ)*x = ((2*k:ℕ):ℝ)*π by
        unfold x
        push_cast
        linear_combination 2*(k:ℝ) * period n,
      sin_nat_mul_pi] at h
  have he (a : Fin n) : 2*(k:ℝ)*node a = mode a.val x := by
    unfold node angle mode x
    ring
  simp only [he]
  exact (mul_eq_zero.mp h).resolve_right (by positivity)

theorem odd_step (t : ℝ) (k : ℕ) :
    sin (mode (k+1) t) - sin (mode k t) = 2*cos (2*((k+1:ℕ):ℝ)*t)*sin t := by
  let z := 2*((k+1:ℕ):ℝ)*t
  rw [show mode (k+1) t = z+t by unfold z mode; ring,
      show mode k t = z-t by unfold z mode; push_cast; ring,sin_add,sin_sub]
  unfold z
  ring
end QGCT.Contrast
