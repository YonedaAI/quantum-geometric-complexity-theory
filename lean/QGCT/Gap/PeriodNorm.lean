module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Squared Hadamard bound with prescribed row limits

The determinant of a normalized Gram matrix is at most one.
The argument uses its nonnegative eigenvalues, their sum
and the tangent line inequality for the exponential.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem gram (A : Matrix ι ι ℝ) (h : A.PosSemidef) (ht : A.trace ≤ Fintype.card ι) :
    A.det ≤ 1 := by
  rw [h.isHermitian.det_eq_prod_eigenvalues]
  rw [h.isHermitian.trace_eq_sum_eigenvalues] at ht
  simp only [RCLike.ofReal_real_eq_id,id_eq] at ht ⊢
  refine le_trans (b := ∏ i, Real.exp (h.isHermitian.eigenvalues i - 1)) ?_ ?_
  · refine prod_le_prod₀ (fun i _ => h.eigenvalues_nonneg i) ?_
    intro i _
    simpa using Real.add_one_le_exp (h.isHermitian.eigenvalues i-1)
  rw [← Real.exp_sum,Real.exp_le_one_iff,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    mul_one,sub_nonpos]
  exact ht

theorem unit_bound (A : Matrix ι ι ℝ) (h : ∀ i, ∑ j, (A i j)^2 ≤ 1) :
    A.det^2 ≤ 1 := by
  have he : (A*Aᴴ).trace ≤ Fintype.card ι := by
    have ht : (A*Aᴴ).trace ≤ ∑ _i : ι, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      simpa [Matrix.diag_apply,Matrix.mul_apply,pow_two] using h i
    simpa using ht
  simpa [det_mul,pow_two] using gram _ (posSemidef_self_mul_conjTranspose A) he

theorem hadamard (A : Matrix ι ι ℝ) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (h : ∀ i, ∑ j, (A i j)^2 ≤ d i) : A.det^2 ≤ ∏ i, d i := by
  let t i := (Real.sqrt (d i))⁻¹
  have hs (i) : (t i)^2 = (d i)⁻¹ := by
    rw [show t i = _ from rfl,inv_pow,Real.sq_sqrt (hd i).le]
  have hu : (diagonal t*A).det^2 ≤ 1 := by
    apply unit_bound
    intro i
    simp only [diagonal_mul,mul_pow,hs,← mul_sum]
    exact (inv_mul_le_iff₀ (hd i)).mpr (by simpa using h i)
  rw [det_mul,det_diagonal,mul_pow,← prod_pow] at hu
  simp only [hs,prod_inv_distrib] at hu
  exact (inv_mul_le_iff₀ (prod_pos fun i _ => hd i)).mp hu |>.trans_eq (mul_one _)

end QGCT.Gap.Cover.Determinants
