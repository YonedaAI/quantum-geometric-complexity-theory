module

public import QGCT.Frames.Marginals
public import QGCT.Walsh.Quadratic

/-!
# Diagonal profiles of a Walsh truncation
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Finset Matrix Cslib QGCT.Walsh

namespace QGCT.WalshGap

variable {d : ℕ} {P : Board d}

-- Dividing by N makes the column correlation the diagonal of P.
def profile (A : Board d) (i : BitString d) : ℝ :=
  (∑ j, kernel false i j * A i j) / (2:ℝ)^d

theorem profile_scale (A : Board d) (t : ℝ) (i : BitString d) :
    profile (t • A) i = t * profile A i := by
  simp only [profile,Matrix.smul_apply,smul_eq_mul,← mul_div_assoc,mul_sum]
  congr 1
  exact sum_congr rfl (fun _ _ => by ring)

theorem profile_column (P : Board d) (i : BitString d) :
    profile (exactMatrix false * P)ᵀ i = P i i := by
  have hn : (2:ℝ)^d ≠ 0 := by positivity
  apply (div_eq_iff hn).mpr
  simp only [Matrix.transpose_apply,Matrix.mul_apply,exactMatrix,of_apply,mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ k, (∑ j, kernel false j i * kernel false j k) * P k i := by
       refine sum_congr rfl (fun k _ => ?_)
       rw [sum_mul]
       exact sum_congr rfl fun j _ => by rw [symmetric_kernel i j, mul_assoc]
    _ = _ := by simp [orthogonal,mul_comm]

theorem profile_complement (P : Board d) (i : BitString d) :
    profile (exactMatrix false * (1 - P)) i = 1 - profile (exactMatrix false * P) i := by
  have h : ∑ j : BitString d, kernel false i j * exactMatrix false i j = (2:ℝ)^d := by
    simp only [exactMatrix,of_apply,Walsh.unit,sum_const,nsmul_eq_mul,mul_one,Frames.count]
  unfold profile
  rw [Matrix.mul_sub,Matrix.mul_one]
  simp only [Matrix.sub_apply,mul_sub,sum_sub_distrib]
  rw [h,sub_div,div_self (by positivity)]

def rotated (x : BitString d → ℝ) (i : BitString d) : ℝ :=
  (∑ j, kernel false i j * x j) / Real.sqrt ((2:ℝ)^d)

theorem rotated_id (x : BitString d → ℝ) (i : BitString d) :
    (∑ j, kernel false i j * x j) = Real.sqrt ((2:ℝ)^d) * rotated x i :=
  by rw [rotated,← mul_div_assoc,mul_comm, mul_div_cancel_right₀ _ (by positivity)]

theorem rotated_norm {x : BitString d → ℝ} (hx : ∑ i, (x i)^2 = 1) :
    ∑ i, (rotated x i)^2 = 1 := by
  have h := Walsh.energy false univ x
  simp only [smul_eq_mul,Real.norm_eq_abs,sq_abs,hx,mul_one] at h
  simp only [rotated,div_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2^d),← sum_div,h,div_self (by positivity : (2:ℝ)^d ≠ 0)]

theorem profile_line {x : BitString d → ℝ} (hp : ∀ i j, P i j = x i * x j)
    (i : BitString d) : profile (exactMatrix false * P) i = (rotated x i)^2 := by
  simp only [profile,rotated,div_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2^d),Matrix.mul_apply,exactMatrix,
    of_apply,hp,← mul_assoc,← sum_mul]
  rw [sq]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

end QGCT.WalshGap
