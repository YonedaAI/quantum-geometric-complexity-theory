module

public import QGCT.Masking.QueryAngles
public import QGCT.Masking.QueryTurns

/-!
# Orthogonality after the controlled rotations

Use the sum and difference of the two rotation angles as the
frequencies to cancel. The same superposition works across every
pair of oracles with those two probabilities.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum Real

namespace Coherent

variable {l : ℕ} {p q α β : ℝ}

theorem cancelling (hq : 0 ≤ q) (hp : p ≤ 1) (hh : 2*q ≤ p) (hl : 1/2 < l*angle p) :
    ∃ (r : Branch → ℕ) (w : Branch → ℝ),
      (∀ i, r i ≤ 64*l) ∧ ∑ i, w i ^ 2 = 1 ∧
      (∑ i, w i ^ 2 * cos (r i * (angle p + angle q))) = 0 ∧
      (∑ i, w i ^ 2 * cos (r i * (angle p - angle q))) = 0 := by
  have h₁ : 1/16 < l * (angle p-angle q) := by
    linarith only [hl,mul_le_mul_of_nonneg_left (angle_gap hq hp hh) (Nat.cast_nonneg l)]
  have h₂ : 1/16 < l * (angle p+angle q) := by
    linarith only [hl,mul_nonneg (Nat.cast_nonneg l) (angle_nonneg q)]
  have h₃ : 1/16 < l * (2*π-(angle p+angle q)) := h₁.trans_le
    (mul_le_mul_of_nonneg_left (by linarith only [angle_le_pi p]) (Nat.cast_nonneg l))
  have h₄ : 1/16 < l * (2*π-(angle p-angle q)) := h₃.trans_le
    (mul_le_mul_of_nonneg_left (by linarith only [angle_nonneg q]) (Nat.cast_nonneg l))
  obtain ⟨r,u,hr,hu,hu',ha⟩ := cancellation_coin h₂ h₃
  obtain ⟨s,v,hs,hv,hv',hb⟩ := cancellation_coin h₁ h₄
  have he (i : Branch) : (√(coefficients u v i))^2 = coefficients u v i :=
    sq_sqrt (div_nonneg (mul_nonneg (hu _) (hv _)) (by norm_num))
  refine ⟨lengths r s,fun i => √(coefficients u v i),?_,?_,?_,?_⟩
  · intro i
    apply (blend_le ..).trans
    unfold turnIndex
    split <;> split <;> omega
  · have ht := blend_product r s u v 0
    simpa only [he,mul_zero,cos_zero,mul_one,hu',hv'] using ht
  · simp only [he,blend_product,ha,zero_mul]
  · simp only [he,blend_product,hb,mul_zero]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x : H} {R S : Gate H}

theorem mixed (hx : ‖x‖ = 1) (hr : Function.Involutive R) (hs : Function.Involutive S)
    (hα : inner ℂ x (R x) = (cos α:ℂ)) (hβ : inner ℂ x (S x) = (cos β:ℂ)) (r : ℕ) :
    inner ℂ (turns x R r) (turns x S r) =
      (cos (r * (α+β)):ℂ) * ((1-inner ℂ (axis x R α) (axis x S β))/2) +
      (cos (r * (α-β)):ℂ) * ((1+inner ℂ (axis x R α) (axis x S β))/2) := by
  rw [turns_formula hx hr hα,turns_formula hx hs hβ,inner_add_left,inner_add_right,
    inner_add_right]
  simp only [inner_smul_left,inner_smul_right,Complex.conj_ofReal,axis_orthogonal hx,
    inner_eq_zero_symm.mpr (axis_orthogonal hx R α),inner_self_eq_norm_sq_to_K,hx,
    mul_add,mul_sub,cos_add,cos_sub]
  push_cast
  ring

variable {n : ℕ} {Z : Type*} [Fintype Z]

theorem cancelled {x : Space n Z} {R S : Gate (Space n Z)}
    (hx : ‖x‖ = 1) (hr : Function.Involutive R) (hs : Function.Involutive S)
    (hα : inner ℂ x (R x) = (cos α:ℂ)) (hβ : inner ℂ x (S x) = (cos β:ℂ))
    {r : Branch → ℕ} {w : Branch → ℝ}
    (ha : (∑ i, w i ^ 2 * cos (r i * (α+β))) = 0)
    (hb : (∑ i, w i ^ 2 * cos (r i * (α-β))) = 0) :
    inner ℂ (pack fun i => (w i:ℂ) • turns x R (r i))
      (pack fun i => (w i:ℂ) • turns x S (r i)) = 0 := by
  have h₁ := congrArg Complex.ofReal ha
  have h₂ := congrArg Complex.ofReal hb
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_zero,Complex.ofReal_mul,mul_add] at h₁ h₂
  rw [pack_inner]
  simp only [inner_smul_left,inner_smul_right,Complex.conj_ofReal,mixed hx hr hs hα hβ,
    ← mul_assoc,← sq,mul_add,sum_add_distrib,← sum_mul,h₁,h₂,zero_mul,zero_add]

end Coherent

end QGCT.Masking
