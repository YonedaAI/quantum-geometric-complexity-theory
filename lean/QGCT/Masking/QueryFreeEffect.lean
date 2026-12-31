module

public import QGCT.Masking.QueryFreeRegular

/-!
# Regularized membership as a binary quantum effect

Let T be the sum of the rank-one operators. The effect T(T+δI)⁻¹
accepts each unit member with probability at least 1−δ. Its value
on any vector is at most the sum of squared overlaps divided by δ.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum
open scoped Classical

namespace Coherent.Free

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {I : Type*} [Fintype I] (v : I → H) {δ : ℝ} (hd : 0 < δ)

theorem inverse_eval (x : H) :
    prob (inverse v hd) x = prob (regular v δ) (inverse v hd x) := by
  rw [prob,prob,solve,← inner_conj_symm x (inverse v hd x),Complex.conj_re]

theorem inverse_pos (x : H) : 0 ≤ prob (inverse v hd) x :=
  (mul_nonneg hd.le (sq_nonneg _)).trans ((regular_lower v δ _).trans_eq (inverse_eval v hd x).symm)

theorem inverse_upper (x : H) : δ * prob (inverse v hd) x ≤ ‖x‖^2 := by
  have hh : prob (inverse v hd) x ≤ ‖x‖ * ‖inverse v hd x‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm ..)
  have hl := (regular_lower v δ (inverse v hd x)).trans_eq (inverse_eval v hd x).symm
  have hp := inverse_pos v hd x
  rcases hp.eq_or_lt with he|he
  · rw [← he,mul_zero]
    exact sq_nonneg _
  apply le_of_mul_le_mul_right _ he
  have hu := pow_le_pow_left₀ hp hh 2
  rw [mul_pow] at hu
  linarith only [mul_le_mul_of_nonneg_left hu hd.le,
    mul_le_mul_of_nonneg_left hl (sq_nonneg ‖x‖)]

theorem inverse_member (i : I) : prob (inverse v hd) (v i) ≤ 1 := by
  have he := inverse_eval v hd (v i)
  rw [regular_eval] at he
  have hp := inverse_pos v hd (v i)
  have hh : prob (inverse v hd) (v i) ^ 2 ≤ prob (inverse v hd) (v i) := by
    apply (pow_le_pow_left₀ hp (Complex.re_le_norm _) 2).trans
    apply (single_le_sum (f := fun j => ‖inner ℂ (v j) (inverse v hd (v i))‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans
    exact (le_add_of_nonneg_right (mul_nonneg hd.le (sq_nonneg _))).trans_eq he.symm
  nlinarith

def test (hd : 0 < δ) : Module.End ℂ H := 1 - (δ:ℂ) • inverse v hd

theorem test_symm : (test v hd).IsSymmetric :=
  LinearMap.IsSymmetric.one.sub (LinearMap.IsSymmetric.smul (Complex.conj_ofReal _)
    (inverse_symm v hd))

theorem test_eval (x : H) : prob (test v hd) x = ‖x‖^2 - δ * prob (inverse v hd) x := by
  simp only [test,prob,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,
    inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

theorem test_valid : IsEffect (test v hd) := by
  intro x
  rw [test_eval]
  exact ⟨sub_nonneg.mpr (inverse_upper v hd x),
    sub_le_self _ (mul_nonneg hd.le (inverse_pos v hd x))⟩

theorem test_member (i : I) (hi : ‖v i‖ = 1) : 1-δ ≤ prob (test v hd) (v i) := by
  rw [test_eval,hi,one_pow]
  exact sub_le_sub_left (mul_le_of_le_one_right hd.le (inverse_member v hd i)) _

theorem test_lower (x : H) :
    δ * prob (test v hd) x ≤ ∑ i, ‖inner ℂ (v i) x‖^2 := by
  let z := inverse v hd x
  have hz : regular v δ z = x := solve v hd x
  have hp : 0 ≤ prob (regular v δ) (x - (δ:ℂ) • z) :=
    (mul_nonneg hd.le (sq_nonneg _)).trans (regular_lower _ _ _)
  have he : inner ℂ z (regular v δ x) = inner ℂ x x := by
    rw [← regular_symm v δ,hz]
  rw [prob,map_sub,map_smul,hz,inner_sub_left,inner_sub_right,inner_smul_right,
    inner_smul_left,inner_sub_right,inner_smul_right,he,Complex.conj_ofReal] at hp
  have hu : (inner ℂ x x).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  have hl : (inner ℂ z x).re = prob (inverse v hd) x := by
    rw [prob,← inner_conj_symm x z,Complex.conj_re]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,
    hu,Complex.ofReal_re,hl] at hp
  rw [test_eval,← gram_eval]
  have hh : (inner ℂ x (regular v δ x)).re = prob (gram v) x + δ*‖x‖^2 :=
    (regular_eval v δ x).trans (by rw [gram_eval])
  linarith only [hh,hp]

end Coherent.Free

end QGCT.Masking
