module

public import QGCT.Masking.QueryExpansion
public import QGCT.Quantum.Observable

/-!
# An averaged bound for involutory coherent queries

Compare a family of involutions to the identity oracle. The sum of
state displacements has norm at most 2 t² times the one-query budget.
This avoids the square-root loss from bounding each displacement
separately. The absolute difference of summed acceptance probabilities
is at most 4 t² times the budget.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum

namespace Coherent

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I]
    {O : I → H ≃ₗᵢ[ℂ] H} {b : ℝ}

abbrev ident (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  LinearIsometryEquiv.refl ℂ H

theorem inner_sum_le (v w : I → H) {a b c : ℝ} (hv : ∑ i, ‖v i‖^2 ≤ a)
    (hw : ∑ i, ‖w i‖^2 ≤ b) (hc : a*b ≤ c^2) (hp : 0 ≤ c) :
    ∑ i, (inner ℂ (v i) (w i)).re ≤ c := by
  apply le_of_sq_le_sq _ hp
  apply le_trans _ ((mul_le_mul hv hw (by positivity) ((by positivity : 0 ≤ ∑ i, ‖v i‖^2).trans hv)).trans hc)
  apply le_trans _ (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖v i‖) (fun i => ‖w i‖))
  apply sq_le_sq.mpr
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ _ =>
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans (le_abs_self _))

theorem norm_of_re_bound {v : H} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : H, ‖x‖ = 1 → (inner ℂ x v).re ≤ c) : ‖v‖ ≤ c := by
  by_cases hv : v = 0
  · simpa [hv] using hc
  have hp := norm_pos_iff.mpr hv
  let x := ((‖v‖⁻¹:ℝ):ℂ) • v
  have hx : ‖x‖ = 1 := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hp.ne']
  have hh := h x hx
  rw [show x = ((‖v‖⁻¹:ℝ):ℂ) • v from rfl,inner_smul_left,Complex.conj_ofReal,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re] at hh
  rwa [sq,inv_mul_cancel_left₀ hp.ne'] at hh

theorem involution_inner (O : H ≃ₗᵢ[ℂ] H) (ho : Function.Involutive O) (v x : H) :
    inner ℂ (v - O v) x = inner ℂ v (x - O x) := by
  rw [inner_sub_left,inner_sub_right]
  have hh := O.inner_map_map v (O x)
  rw [ho x] at hh
  rw [hh]

theorem involution_twice (O : H ≃ₗᵢ[ℂ] H) (ho : Function.Involutive O) (v x : H) :
    (inner ℂ (v - O v) (x - O x)).re = 2 * (inner ℂ v (x - O x)).re := by
  rw [involution_inner O ho,map_sub,ho x,inner_sub_right,inner_sub_right,
    inner_sub_right,Complex.sub_re,Complex.sub_re,Complex.sub_re]
  ring

theorem disturbance (ho : ∀ i, Function.Involutive (O i))
    (hb : QueryBudget (ident H) O (fun _ => 1) b) (hb' : 0 ≤ b)
    (x : H) (hx : ‖x‖ = 1) (y : I → H) (t : ℕ)
    (hy : ∑ i, ‖x - y i‖ ^ 2 ≤ 4 * (t:ℝ)^2 * b) :
    ‖∑ i, (y i - O i (y i))‖ ≤ 2*b+4*t*b := by
  apply norm_of_re_bound (by positivity)
  intro v hv
  have hh (z : H) (hz : ‖z‖ = 1) : ∑ i, ‖z - O i z‖^2 ≤ 4*b := by
    simpa [ident] using hb z hz
  have h₁ : ∑ i, (inner ℂ v (x - O i x)).re ≤ 2*b := by
    have ht := inner_sum_le (fun i => v - O i v) (fun i => x - O i x)
      (hh v hv) (hh x hx) (le_of_eq (by ring : 4*b*(4*b) = (4*b)^2)) (by positivity)
    simp only [involution_twice _ (ho _),← mul_sum] at ht
    linarith
  have h₂ : ∑ i, (inner ℂ (v - O i v) (y i - x)).re ≤ 4*t*b := by
    apply inner_sum_le _ _ (hh v hv)
    · simpa only [norm_sub_rev x] using hy
    · exact le_of_eq (by ring)
    · positivity
  rw [inner_sum,Complex.re_sum]
  apply le_trans _ (add_le_add h₁ h₂)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [involution_inner _ (ho i),map_sub,← Complex.add_re,← inner_add_right]
  exact le_of_eq (congrArg (fun z => (inner ℂ v z).re) (by abel))

end Coherent

end QGCT.Masking
