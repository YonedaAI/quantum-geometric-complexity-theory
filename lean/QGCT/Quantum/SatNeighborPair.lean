module

public import QGCT.Quantum.QuerySimulation

/-!
# Squared separation and a local coherent query step
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatNeighbor

variable {X A Z : Type*} [Fintype X] [Fintype A] [Fintype Z]
    {f g : A → Bool} {v w : QuerySpace A Z}
/-- Minimum separation in squared distance compatible
with the required probability gap. -/
def separation (δ : ℝ) := 2 * (1 - Real.sqrt (1 - δ ^ 2))

lemma separation_nonneg (δ : ℝ) : 0 ≤ separation δ := by
  have h : Real.sqrt (1 - δ ^ 2) ≤ 1 :=
    (Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))).trans_eq (by simp)
  unfold separation
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr h)

@[simp] lemma separation_one : separation 1 = 2 := by simp [separation]

lemma separation_third : 1 / 9 ≤ separation (1 / 3) := by
  have h : Real.sqrt (1 - (1:ℝ)/3 ^ 2) ≤ 17/18 := by
    rw [Real.sqrt_le_iff]
    norm_num
  unfold separation
  rw [div_pow,one_pow]
  linarith

lemma distinguish {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {B : Module.End ℂ H}
    (hb : IsEffect B) {δ : ℝ} (hd : 0 ≤ δ) (hg : δ ≤ |prob B u - prob B v|) :
    separation δ ≤ ‖u - v‖ ^ 2 := by
  have hi := bias_sq_le B hb u v hu hv
  have hj := pow_le_pow_left₀ hd hg 2
  rw [sq_abs] at hj
  have hk := Real.le_sqrt_of_sq_le (show ‖inner ℂ u v‖ ^ 2 ≤ 1 - δ ^ 2 by linarith)
  rw [norm_sub_sq (𝕜 := ℂ),hu,hv,separation]
  change _ ≤ 1 ^ 2 - 2 * (inner ℂ u v).re + 1 ^ 2
  linarith only [hk,Complex.re_le_norm (inner ℂ u v)]

private lemma pair (u v : ℂ) : ‖u - v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2).trans
    (by nlinarith only [sq_nonneg (‖u‖ - ‖v‖)])

lemma oracle_step (f g : A → Bool) (v w : QuerySpace A Z) :
    ‖bitOracle Z f v - bitOracle Z g w‖ ^ 2 ≤ ‖v - w‖ ^ 2 +
      2 * (‖differenceProjection Z f g v‖ ^ 2 + ‖differenceProjection Z g f w‖ ^ 2) := by
  simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun z _ => ?_
  by_cases h : f a = g a
  · cases hg : g a <;> simp [h,hg,differenceProjection,add_comm]
  simp only [PiLp.sub_apply,bitOracle_apply,differenceProjection,select_apply,
    decide_eq_true_eq,ite_eq_left h,ite_eq_left (Ne.symm h)]
  refine le_add_of_nonneg_of_le (add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
  have ht := pair (v ((a,z),true ^^ f a)) (w ((a,z),true ^^ g a))
  have hf := pair (v ((a,z),false ^^ f a)) (w ((a,z),false ^^ g a))
  cases h₁ : f a <;> cases h₂ : g a <;> simp [h₁,h₂] at ht hf ⊢ <;> linarith only [ht,hf]


end QGCT.Quantum.SatNeighbor
