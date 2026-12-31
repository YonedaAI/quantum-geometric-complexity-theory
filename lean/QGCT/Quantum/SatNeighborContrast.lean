module

public import QGCT.Quantum.SatNeighborCrossing

/-!
# Pricing only the minus component of the response qubit
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatNeighbor

variable {X A Z : Type*} [Fintype X] [Fintype A] [Fintype Z]
    {W : X → X → ℝ} {D : Process X A Z} {T : ℕ}
/-- Absolute difference of the two target amplitudes at fixed address
and workspace. Its square divided by two is the Born mass in the minus
direction of the response qubit. -/
def contrast (v : QuerySpace A Z) (u : A × Z) : ℝ := ‖v (u,false) - v (u,true)‖

lemma contrast_mass (v : QuerySpace A Z) :
    ∑ u, contrast v u ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type (α₂:=Bool),mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [contrast,Fintype.sum_bool]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    (by nlinarith only [sq_nonneg (‖v (u,true)‖ - ‖v (u,false)‖)])

private lemma exchange_pair (a b c d : ℂ) :
    ‖a - d‖ ^ 2 + ‖b - c‖ ^ 2 ≤
      ‖a - c‖ ^ 2 + ‖b - d‖ ^ 2 + 2 * (‖a - b‖ * ‖c - d‖) := by
  have h := (Complex.re_le_norm (inner ℂ (a-b) (c-d))).trans
    (norm_inner_le_norm (𝕜:=ℂ) (a-b) (c-d))
  rw [inner_sub_left,inner_sub_right,inner_sub_right,Complex.sub_re,
    Complex.sub_re,Complex.sub_re] at h
  rw [norm_sub_sq (𝕜:=ℂ) a d,norm_sub_sq (𝕜:=ℂ) b c,norm_sub_sq (𝕜:=ℂ) a c,
    norm_sub_sq (𝕜:=ℂ) b d]
  change RCLike.re (inner ℂ a c) - RCLike.re (inner ℂ a d) -
    (RCLike.re (inner ℂ b c) - RCLike.re (inner ℂ b d)) ≤ _ at h
  linarith only [h]

lemma contrast_step (f g : A → Bool) (v w : QuerySpace A Z) :
    ‖bitOracle Z f v - bitOracle Z g w‖ ^ 2 ≤ ‖v - w‖ ^ 2 +
      2 * ∑ u : A × Z, if f u.1 ≠ g u.1 then contrast v u * contrast w u else 0 := by
  simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type (α₂:=Bool),mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun ⟨a,z⟩ _ => ?_
  have h := exchange_pair (v ((a,z),false)) (v ((a,z),true))
    (w ((a,z),false)) (w ((a,z),true))
  simp only [Fintype.sum_bool,PiLp.sub_apply,bitOracle_apply,contrast]
  cases f a <;> cases g a <;> simp <;> linarith only [h]

end QGCT.Quantum.SatNeighbor
