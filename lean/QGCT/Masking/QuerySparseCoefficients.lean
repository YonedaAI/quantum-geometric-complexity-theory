module

public import QGCT.Masking.QuerySparseAmplify

/-!
# A single parity coefficient controls any projected phase statistic

Cauchy–Schwarz bounds the total variation of the signed coefficient
list by the square root of the energy. Each pair of columns uses
exactly the concatenated tuple, even in the presence of repeats.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum QGCT.Moments
open scoped Classical

namespace Coherent.Sparsify.ListFrame

open Cycles (row row_moment)
open Coherent.Dense (mask mask_char Tuples)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {I : Type} [Fintype I] {n t c k : ℕ} {f g : BooleanFunction n} {δ R : ℝ}

def coefficient (D : ListFrame n t I H) (p : I × I) :=
  D.p p.1 * D.p p.2 * (inner ℂ (D.x p.1) (D.x p.2)).re

theorem mass (D : ListFrame n t I H) (he : D.energy ≤ R) :
    ∑ p, |D.coefficient p| ≤ Real.sqrt R := by
  let a (p : I × I) := |D.p p.1 * D.p p.2|
  let b (p : I × I) := |(inner ℂ (D.x p.1) (D.x p.2)).re|
  have ha : ∑ p, a p ^ 2 ≤ 1 := by
    simp only [a,sq_abs,mul_pow,Fintype.sum_prod_type,← sum_mul_sum]
    exact (mul_le_of_le_one_left (by positivity) D.unit).trans D.unit
  have hb : ∑ p, b p ^ 2 ≤ R := by
    refine le_trans ?_ he
    rw [Fintype.sum_prod_type]
    apply sum_le_sum
    intro i _
    apply le_trans _ (D.frame (D.x i))
    exact sum_le_sum fun j _ =>
      pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have hh := sum_mul_sq_le_sq_mul_sq univ a b
  have hh' : (∑ p, a p * b p) ^ 2 ≤ R :=
    hh.trans ((mul_le_of_le_one_left (by positivity) ha).trans hb)
  simp only [coefficient,abs_mul,a,b] at hh' ⊢
  exact Real.le_sqrt_of_sq_le hh'

theorem pair (D : ListFrame n t I H) (Z : I → Tuples n k) (hs : D.S = fun i => mask (Z i))
    (f : BooleanFunction n) (i j : I) :
    (inner ℂ (D.entry i f) (D.entry j f)).re =
      D.coefficient (i,j) * ∏ r, sign (f (Fin.append (Z i) (Z j) r)) := by
  simp only [entry,coefficient,hs,mask_char,Fin.prod_univ_add,Fin.append_left,Fin.append_right,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.re_ofReal_mul]
  ring

theorem expansion_rows (D : ListFrame n t I H) (Z : I → Tuples n k)
    (hs : D.S = fun i => mask (Z i)) (f : BooleanFunction n) (c : ℕ) :
    ∑ a, ‖D.value (row f c a)‖^2 =
      ∑ p, D.coefficient p * moment f (Fin.append (Z p.1) (Z p.2)) ^ c := by
  have hh (y : BooleanFunction n) : ‖D.value y‖^2 =
      ∑ p, D.coefficient p * ∏ r, sign (y (Fin.append (Z p.1) (Z p.2) r)) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change (inner ℂ (D.value y) (D.value y)).re = _
    simp only [value,sum_inner,inner_sum,Complex.re_sum,Fintype.sum_prod_type,D.pair Z hs]
    rw [sum_comm]
  simp only [hh]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => by rw [← mul_sum,row_moment]

theorem parity_bound (D : ListFrame n t I H) (Z : I → Tuples n k)
    (hs : D.S = fun i => mask (Z i)) (he : D.energy ≤ R) (hd : 0 ≤ δ)
    (hc : Cycles.Close f g c (2*k) δ) :
    D.cross (contrast (row f c) (row g c)) D ≤ Real.sqrt R * δ := by
  rw [self_contrast,D.expansion_rows Z hs,D.expansion_rows Z hs,← sum_sub_distrib]
  have hh : Cycles.Close f g c (k+k) δ := by rwa [← two_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (D.mass he) hd)
  rw [sum_mul]
  apply sum_le_sum
  intro p _
  rw [← mul_sub]
  exact (le_abs_self _).trans ((abs_mul ..).trans_le
    (mul_le_mul_of_nonneg_left (hh _) (abs_nonneg _)))

end Coherent.Sparsify.ListFrame

end QGCT.Masking
