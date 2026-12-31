module

public import QGCT.Masking.QuerySparseEffect

/-!
# Polarization and compression of signed objectives

An arbitrary linear functional on acceptance probabilities can be
retained up to the square-root factor, using the symmetric or antisymmetric
combination of two lists. There is no increase in oracle calls.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum
open scoped Classical

namespace Coherent.Sparsify.ListFrame

open Fingerprint
open Coherent.Dense.Quadratic (Sparse)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {I J : Type} [Fintype I] [Fintype J] {n t q s : ℕ} {R : ℝ}

def join (D : ListFrame n t I H) (E : ListFrame n t J H) (b : Bool) :
    ListFrame n t (I ⊕ J) H where
  S := Sum.elim D.S E.S
  length := by rintro (i|j);exact D.length i;exact E.length j
  p := Sum.elim (fun i => D.p i / 2) (fun j => (if b then E.p j else -E.p j)/2)
  unit := by
    cases b <;> simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,
      ite_true,ite_false,div_pow,neg_sq,← sum_div] <;> linarith only [D.unit,E.unit]
  x := Sum.elim (fun i => (1/2:ℂ) • D.x i) (fun j => (1/2:ℂ) • E.x j)
  frame z := by
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,inner_smul_right,norm_mul,
      norm_div,norm_one,Complex.norm_ofNat,mul_pow,← mul_sum]
    linarith only [D.frame z,E.frame z,sq_nonneg ‖z‖]

theorem join_value (D : ListFrame n t I H) (E : ListFrame n t J H) (b : Bool)
    (f : BooleanFunction n) :
    (D.join E b).value f = (1/4:ℂ) • (if b then D.value f + E.value f
      else D.value f - E.value f) := by
  cases b <;> simp only [value,join,entry,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Bool.false_eq_true,ite_true,ite_false,smul_add,sub_eq_add_neg,smul_sum,← sum_neg_distrib,
    smul_smul,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat,← neg_smul]
  all_goals
    congr 1 <;> apply sum_congr rfl <;> intro i _ <;> congr 1 <;> ring

theorem polarize (D : ListFrame n t I H) (E : ListFrame n t J H) (f : BooleanFunction n) :
    (inner ℂ (D.value f) (E.value f)).re =
      4 * (‖(D.join E true).value f‖^2 - ‖(D.join E false).value f‖^2) := by
  simp only [join_value,Bool.false_eq_true,ite_true,ite_false,norm_smul,norm_div,norm_one,
    Complex.norm_ofNat,mul_pow,norm_add_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ)]
  change (inner ℂ (D.value f) (E.value f)).re = 4 * ((1 / 4)^2 *
    (‖D.value f‖^2 + 2 * (inner ℂ (D.value f) (E.value f)).re + ‖E.value f‖^2) -
    (1 / 4)^2 * (‖D.value f‖^2 - 2 * (inner ℂ (D.value f) (E.value f)).re + ‖E.value f‖^2))
  ring

variable [FiniteDimensional ℂ H]

theorem choice (D E : ListFrame n t (Fin s) H) (L : Functional n) (hq : s ≤ 2^q) :
    ∃ F : Experiment n t, Sparse F (q+4) (fun _ => 0) ∧ D.cross L E ≤ 8 * |L F.accept| := by
  have hm : Fintype.card (Fin s ⊕ Fin s) + 1 ≤ 2^(q+2) := by
    rw [Fintype.card_sum,Fintype.card_fin,pow_add]
    linarith [show 0 < 2^q by positivity]
  choose F hs hF using fun b => (D.join E b).test hm
  have he : D.cross L E = 4 * (L (F true).accept - L (F false).accept) := by
    rw [← map_sub,← smul_eq_mul,← map_smul]
    apply congrArg L
    funext f
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,hF,polarize]
  have hp := le_abs_self (L (F true).accept)
  have hn := neg_le_abs (L (F false).accept)
  by_cases h : |L (F false).accept| ≤ |L (F true).accept|
  · exact ⟨F true,hs true,by linarith only [h,he,hp,hn]⟩
  · exact ⟨F false,hs false,by linarith only [h,he,hp,hn]⟩

theorem compress_test (D : ListFrame n t I H) (E : ListFrame n t J H) (L : Functional n)
    (h : 0 < D.cross L E) (he : D.energy ≤ R) (hs : 0 < s) (hr : (s:ℝ) ≤ R) (hq : s ≤ 2^q) :
    ∃ F : Experiment n t, Sparse F (q+4) (fun _ => 0) ∧
      Real.sqrt (s/R) * D.cross L E ≤ 2048 * |L F.accept| := by
  obtain ⟨U,V,huv⟩ := D.compress E L h he hs hr
  obtain ⟨F,hF,hb⟩ := U.choice V L hq
  exact ⟨F,hF,by linarith only [huv,hb]⟩

end Coherent.Sparsify.ListFrame

end QGCT.Masking
