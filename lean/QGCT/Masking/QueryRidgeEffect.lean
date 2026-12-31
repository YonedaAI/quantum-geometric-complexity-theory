module

public import QGCT.Masking.QueryEnergyPrice

/-!
# A pointwise estimate for regularized membership

The effect A(A+I)⁻¹ accepts each unit member with probability at
least one half. Its acceptance on any unit vector is at most one
quarter of one plus the sum of squared overlaps. Both estimates
have equality on an isolated orthogonal member.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum
open scoped Classical

namespace Coherent.Dense.Ridge

open Free (gram regular regular_eval regular_lower inverse_eval inverse_pos
  test test_eval solve regular_symm gram_eval)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {I : Type*} [Fintype I] (v : I → H)

def effect := test v zero_lt_one

theorem member (i : I) (hi : ‖v i‖ = 1) :
    1/2 ≤ prob (effect v) (v i) := by
  let z := Free.inverse v zero_lt_one (v i)
  let p := prob (Free.inverse v zero_lt_one) (v i)
  have he : p = ∑ j, ‖inner ℂ (v j) z‖^2 + ‖z‖^2 := by
    unfold p z
    rw [inverse_eval,regular_eval,one_mul]
  have hp : 0 ≤ p := inverse_pos ..
  have hu : p ≤ ‖inner ℂ (v i) z‖ := Complex.re_le_norm _
  have hs : p^2 ≤ ∑ j, ‖inner ℂ (v j) z‖^2 :=
    (pow_le_pow_left₀ hp hu 2).trans
      (single_le_sum (f := fun j => ‖inner ℂ (v j) z‖^2)
        (fun _ _ => sq_nonneg _) (mem_univ i))
  have hh : p ≤ ‖z‖ := hu.trans ((norm_inner_le_norm ..).trans_eq (by rw [hi,one_mul]))
  have hl : p ≤ 1/2 := by nlinarith [pow_le_pow_left₀ hp hh 2]
  rw [effect,test_eval,hi,one_pow,one_mul]
  change _ ≤ 1-p
  linarith

theorem tangent (x : H) :
    4*prob (effect v) x ≤ ‖x‖^2 + ∑ i, ‖inner ℂ (v i) x‖^2 := by
  let z := Free.inverse v zero_lt_one x
  have hz : regular v 1 z = x := solve v zero_lt_one x
  have hp : 0 ≤ prob (regular v 1) (x - (2:ℂ) • z) :=
    (mul_nonneg zero_le_one (sq_nonneg _)).trans (regular_lower _ _ _)
  have he : inner ℂ z (regular v 1 x) = inner ℂ x x := by
    rw [← regular_symm v 1,hz]
  rw [prob,map_sub,map_smul,hz,inner_sub_left,inner_sub_right,inner_smul_right,
    inner_smul_left,inner_sub_right,inner_smul_right,he,map_ofNat] at hp
  have hu : (inner ℂ x x).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  have hl : (inner ℂ z x).re = prob (Free.inverse v zero_lt_one) x := by
    rw [prob,← inner_conj_symm x z,Complex.conj_re]
  simp only [Complex.sub_re,Complex.mul_re,show (2:ℂ).im = 0 by norm_num,zero_mul,sub_zero,
    hu,show (2:ℂ).re = 2 by norm_num,hl] at hp
  rw [effect,test_eval,one_mul]
  have hh : (inner ℂ x (regular v 1 x)).re = (∑ i, ‖inner ℂ (v i) x‖^2) + 1*‖x‖^2 :=
    regular_eval v 1 x
  linarith only [hh,hp]

end Coherent.Dense.Ridge

end QGCT.Masking
