module

public import QGCT.Contrast.Rank

/-!
# Two complementary ways to test squared error
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Contrast

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {I J : Type*} [Fintype I] [Fintype J]
variable {w v : Matrix I J ℝ} {t : ℝ}

theorem mean_le_square (hw : Law w) (f : I → J → ℝ) :
    (mean w f)^2 ≤ mean w (fun i j => (f i j)^2) := by
  let m := mean w f
  have h := mean_mono (f:=fun i j => 2*m*f i j-m^2) (g:=fun i j => (f i j)^2) hw
    (fun i j => by nlinarith only [sq_nonneg (f i j-m)])
  rw [mean_sub,mean_mul,mean_const hw] at h
  change 2*m*m-m^2 ≤ _ at h
  convert h using 1
  unfold m
  ring

theorem l1_sq (hw : Law w) (U A : Matrix I J ℝ) : (l1 w U A)^2 ≤ mse w U A := by
  simpa only [l1,mse,sq_abs] using mean_le_square hw (fun i j => |U i j-A i j|)

theorem mse_nonneg (hw : Law w) (U A : Matrix I J ℝ) : 0 ≤ mse w U A :=
  (sq_nonneg _).trans (l1_sq hw U A)

def pool (t : ℝ) (w v : Matrix I J ℝ) := (1-t) • w + t • v

theorem pooled (hw : Law w) (hv : Law v) (ht : 0 ≤ t) (ht' : t ≤ 1) : Law (pool t w v) where
  pos i j := add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (hw.pos i j)) (mul_nonneg ht (hv.pos i j))
  total := by
    simp only [pool,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      sum_add_distrib,←mul_sum,hw.total,hv.total]
    ring

theorem mse_pool (t : ℝ) (w v U A : Matrix I J ℝ) :
    mse (pool t w v) U A = (1-t)*mse w U A + t*mse v U A := by
  simp only [mse,mean,pool,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    add_mul,sum_add_distrib,mul_assoc,mul_sum]

variable {n : ℕ} [NeZero n]
def flat (n : ℕ) : Board n := Matrix.of fun _ _ => ((n:ℝ)^2)⁻¹

theorem uniform (n : ℕ) [NeZero n] : Law (flat n) where
  pos _ _ := inv_nonneg.mpr (sq_nonneg _)
  total := by
    simp only [flat,Matrix.of_apply,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ←mul_assoc,←sq,mul_inv_cancel₀ (pow_ne_zero 2 (size_pos n).ne')]

theorem flat_energy (A : Board n) : (n:ℝ)^2 * mean (flat n) (fun i j => (A i j)^2) = energy A := by
  simp only [mean,energy,flat,Matrix.of_apply,←mul_sum,
    ←mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 (size_pos n).ne'),one_mul]

omit [NeZero n] in
theorem sign_square (i j : Fin n) : (order n i j)^2 = 1 := by
  simp only [order,Matrix.of_apply,sign]
  split <;> norm_num

theorem flat_upper (A : Board n) :
    energy A ≤ (n:ℝ)^2 * (2 + 2*mse (flat n) (order n) A) := by
  have h := mean_mono (uniform n) (f:=fun i j => (A i j)^2)
    (g:=fun i j => 2+2*(order n i j-A i j)^2) (fun i j => by
      nlinarith only [sign_square i j,sq_nonneg (2*order n i j-A i j)])
  rw [mean_add,mean_const (uniform n),mean_mul] at h
  rw [←flat_energy]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
end QGCT.Contrast
