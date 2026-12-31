module

public import QGCT.Masking.QueryCycleIntegrated

/-!
# A bounded binary effect from an almost orthogonal family

Each vector has norm one. The absolute inner product of two distinct
vectors is at most ε. If the number of vectors times ε is at most
one, half the sum of their rank-one effects is a valid effect.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum
open scoped Classical

namespace Coherent.Dense

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Type*} [Fintype J] {v : J → H} {ε : ℝ}

structure Frame (v : J → H) (ε : ℝ) : Prop where
  unit : ∀ i, ‖v i‖ = 1
  off : ∀ i j, i ≠ j → ‖inner ℂ (v i) (v j)‖ ≤ ε
  nonneg : 0 ≤ ε
  count : Fintype.card J * ε ≤ 1

theorem Frame.synthesis (h : Frame v ε) (z : J → ℂ) :
    ‖∑ i, z i • v i‖^2 ≤ 2 * ∑ i, ‖z i‖^2 := by
  have he (i j : J) : ‖inner ℂ (z i • v i) (z j • v j)‖ ≤
      (if i = j then ‖z i‖^2 else 0) + ‖z i‖ * (‖z j‖ * ε) := by
    rw [inner_smul_left,inner_smul_right,norm_mul,norm_mul,RCLike.norm_conj]
    by_cases hi : i = j
    · subst j
      rw [ite_eq_left rfl,inner_self_eq_norm_sq_to_K,h.unit]
      have := h.nonneg
      simpa [sq] using (show ‖z i‖ * ‖z i‖ ≤ ‖z i‖ * ‖z i‖ + ‖z i‖ * (‖z i‖ * ε) from
        le_add_of_nonneg_right (by positivity))
    rw [ite_eq_right hi,zero_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.off i j hi)
      (norm_nonneg _)) (norm_nonneg _)
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  apply (Complex.re_le_norm _).trans
  rw [sum_inner]
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (fun i _ => show ‖inner ℂ (z i • v i) (∑ j, z j • v j)‖ ≤
      ∑ j, ((if i = j then ‖z i‖^2 else 0) + ‖z i‖ * (‖z j‖ * ε)) by
    rw [inner_sum]
    exact (norm_sum_le ..).trans (sum_le_sum fun j _ => he i j))).trans
  have hl := sum_mul_sq_le_sq_mul_sq univ (fun _ : J => (1:ℝ)) (fun i => ‖z i‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ] at hl
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum,← sum_mul]
  rw [two_mul]
  apply add_le_add_right
  rw [← mul_assoc,← sq]
  apply (mul_le_mul_of_nonneg_right hl h.nonneg).trans
  rw [mul_right_comm]
  exact mul_le_of_le_one_left (by positivity) h.count

theorem Frame.analysis (h : Frame v ε) (x : H) :
    ∑ i, ‖inner ℂ (v i) x‖^2 ≤ 2 * ‖x‖^2 := by
  let z := fun i => inner ℂ (v i) x
  let y := ∑ i, z i • v i
  let S := ∑ i, ‖z i‖^2
  have he : inner ℂ y x = (S:ℂ) := by
    unfold y S
    rw [sum_inner,Complex.ofReal_sum]
    exact sum_congr rfl fun i _ => by rw [inner_smul_left,Complex.ofReal_pow]; exact Complex.conj_mul' _
  have hs : 0 ≤ S := by unfold S; positivity
  have ht := norm_inner_le_norm y x (𝕜 := ℂ)
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs] at ht
  have hu := pow_le_pow_left₀ hs ht 2
  rw [mul_pow] at hu
  have hr : S^2 ≤ (2*S)*‖x‖^2 :=
    hu.trans (mul_le_mul_of_nonneg_right (h.synthesis z) (sq_nonneg _))
  change S ≤ _
  by_contra! hi
  exact hr.not_gt (by nlinarith [mul_pos (show 0 < S by nlinarith) (sub_pos.mpr hi)])

def effect (v : J → H) : Module.End ℂ H := ∑ i, scaledRankOne (v i) 2

theorem effect_symm (v : J → H) : (effect v).IsSymmetric := by
  intro x y
  rw [effect,LinearMap.sum_apply,LinearMap.sum_apply,sum_inner,inner_sum]
  exact sum_congr rfl fun i _ => scaledRankOne_symmetric (v i) 2 x y

theorem effect_eval (v : J → H) (x : H) :
    prob (effect v) x = (∑ i, ‖inner ℂ (v i) x‖^2)/2 := by
  rw [sum_div]
  simp_rw [← prob_scaledRankOne]
  simp only [effect,prob,LinearMap.sum_apply,inner_sum,Complex.re_sum]

theorem Frame.valid (h : Frame v ε) : IsEffect (effect v) := by
  intro x
  rw [effect_eval,div_le_iff₀ (by norm_num),mul_comm]
  exact ⟨by positivity,h.analysis x⟩

end Coherent.Dense

end QGCT.Masking
