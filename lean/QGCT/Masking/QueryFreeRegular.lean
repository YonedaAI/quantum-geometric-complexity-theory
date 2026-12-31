module

public import QGCT.Masking.QueryDenseInverse

/-!
# A regularized inverse for a family of row vectors

The vectors need not be independent, distinct, or well conditioned.
Adding a strictly positive diagonal term gives an invertible
symmetric operator on every finite-dimensional complex space.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum
open scoped Classical

namespace Coherent.Free

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {I : Type*} [Fintype I] (v : I → H) {δ : ℝ}

def gram (v : I → H) : Module.End ℂ H := ∑ i, scaledRankOne (v i) 1

theorem gram_symm : (gram v).IsSymmetric := by
  intro x y
  rw [gram,LinearMap.sum_apply,LinearMap.sum_apply,sum_inner,inner_sum]
  exact sum_congr rfl fun i _ => scaledRankOne_symmetric (v i) 1 x y

theorem gram_eval (x : H) : prob (gram v) x = ∑ i, ‖inner ℂ (v i) x‖^2 := by
  have he (i) : ‖inner ℂ (v i) x‖^2 = prob (scaledRankOne (v i) 1) x := by
    rw [prob_scaledRankOne,div_one]
  simp only [he,gram,prob,LinearMap.sum_apply,inner_sum,Complex.re_sum]

def regular (δ : ℝ) := gram v + (δ:ℂ) • (1 : Module.End ℂ H)

theorem regular_symm (δ : ℝ) : (regular v δ).IsSymmetric :=
  (gram_symm v).add (LinearMap.IsSymmetric.smul (Complex.conj_ofReal _) LinearMap.IsSymmetric.one)

theorem regular_eval (δ : ℝ) (x : H) :
    prob (regular v δ) x = ∑ i, ‖inner ℂ (v i) x‖^2 + δ * ‖x‖^2 := by
  rw [← gram_eval]
  simp only [regular,prob,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,
    inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

theorem regular_lower (δ : ℝ) (x : H) : δ * ‖x‖^2 ≤ prob (regular v δ) x :=
  (le_add_of_nonneg_left (by positivity : 0 ≤ ∑ i, ‖inner ℂ (v i) x‖^2)).trans_eq
    (regular_eval v δ x).symm

theorem regular_injective (hd : 0 < δ) : Function.Injective (regular v δ) := by
  intro x y h
  have hh := regular_lower v δ (x-y)
  rw [prob,map_sub,h,sub_self,inner_zero_right,Complex.zero_re] at hh
  have hl : ‖x-y‖^2 ≤ 0 := nonpos_of_mul_nonpos_right hh hd
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x-y)]))

variable [FiniteDimensional ℂ H] (hd : 0 < δ)

def inverse (hd : 0 < δ) : Module.End ℂ H :=
  (LinearEquiv.ofBijective (regular v δ) ⟨regular_injective v hd,
    LinearMap.injective_iff_surjective.mp (regular_injective v hd)⟩).symm.toLinearMap

theorem solve (x : H) : regular v δ (inverse v hd x) = x :=
  (LinearEquiv.ofBijective (regular v δ) ⟨regular_injective v hd,
    LinearMap.injective_iff_surjective.mp (regular_injective v hd)⟩).apply_symm_apply x

theorem inverse_symm : (inverse v hd).IsSymmetric := by
  intro x y
  have he := regular_symm v δ (inverse v hd x) (inverse v hd y)
  rw [solve,solve] at he
  exact he.symm

end Coherent.Free

end QGCT.Masking
