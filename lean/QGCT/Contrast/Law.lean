module

public import QGCT.Contrast.Frames

/-!
# A single joint distribution exact for every mean absolute error
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Contrast

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Real Factorization

variable {I J : Type*} [Fintype I] [Fintype J]
def mean (w : Matrix I J ℝ) (f : I → J → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * f i j

structure Law (w : Matrix I J ℝ) : Prop where
  pos : ∀ i j, 0 ≤ w i j
  total : (∑ i, ∑ j, w i j) = 1

theorem mean_const {w : Matrix I J ℝ} (h : Law w) (t : ℝ) :
    mean w (fun _ _ => t) = t := by
  simp only [mean,←sum_mul,h.total,one_mul]

theorem mean_mono {w : Matrix I J ℝ} (hw : Law w) {f g : I → J → ℝ}
    (h : ∀ i j, f i j ≤ g i j) : mean w f ≤ mean w g :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h i j) (hw.pos i j)

theorem mean_mul (w : Matrix I J ℝ) (t : ℝ) (f : I → J → ℝ) :
    mean w (fun i j => t * f i j) = t * mean w f := by
  simp only [mean,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem mean_sub (w : Matrix I J ℝ) (f g : I → J → ℝ) :
    mean w (fun i j => f i j-g i j) = mean w f - mean w g := by
  simp only [mean,mul_sub,sum_sub_distrib]

theorem mean_add (w : Matrix I J ℝ) (f g : I → J → ℝ) :
    mean w (fun i j => f i j+g i j) = mean w f + mean w g := by
  simp only [mean,mul_add,sum_add_distrib]

def l1 (w U A : Matrix I J ℝ) := mean w fun i j => |U i j-A i j|
def mse (w U A : Matrix I J ℝ) := mean w fun i j => (U i j-A i j)^2

variable {n : ℕ} [NeZero n]

def joint (n : ℕ) : Board n :=
  Matrix.of fun i j => |rot i j| / ((n:ℝ) * width n)

theorem law (n : ℕ) [NeZero n] : Law (joint n) where
  pos i j := div_nonneg (abs_nonneg _) (mul_pos (size_pos n) (width_pos n)).le
  total := by
    simp only [joint,Matrix.of_apply,←sum_div,rot_mass]
    exact div_self (mul_pos (size_pos n) (width_pos n)).ne'

omit [NeZero n] in
theorem abs_sign (i j : Fin n) : |sign i j| = 1 := by simp [sign]; split <;> simp

theorem difference (A : Board n) :
    n * width n * (1-l1 (joint n) (order n) A) ≤ pairing A := by
  have he : n * width n * l1 (joint n) (order n) A =
      ∑ i, ∑ j, |rot i j| * |sign i j - A i j| := by
    simp only [l1,mean,joint,Matrix.of_apply,order,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [←mul_assoc,mul_div_cancel₀ _ (mul_pos (size_pos n) (width_pos n)).ne']
  rw [mul_sub,he,mul_one,←order_value]
  unfold pairing
  simp only [←sum_sub_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [order,Matrix.of_apply,sub_le_comm,←mul_sub,←abs_mul]
  exact le_abs_self _

omit [NeZero n] in
theorem scaled_loss {w : Board n} (hw : Law w) {t : ℝ} (ht : t ≤ 1) :
    l1 w (order n) (t • order n) = 1-t := by
  have hh (i j : Fin n) : |sign i j-t*sign i j| = 1-t := by
    rw [←one_sub_mul,abs_mul,abs_sign,mul_one,abs_of_nonneg (sub_nonneg.mpr ht)]
  simp only [l1,order,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,hh]
  exact mean_const hw _
end QGCT.Contrast
