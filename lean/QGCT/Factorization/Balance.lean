module

public import QGCT.Factorization.Bound

/-!
# Reciprocal rescaling converts the energy estimate to a product bound
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Factorization

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {T : Type*} [LinearOrder T] [Fintype T] {m k : ℕ} {ε δ X Y : ℝ}

theorem product (x y : T → H)
    (hs : ∀ i j, i < j → |⟪x i,y j⟫| ≤ ε ∧ 1-ε ≤ ⟪x j,y i⟫)
    (hm : 2*ε < m*δ) (hd : 2*δ ≤ 1-2*ε) (hδ : 0 ≤ δ)
    (hx : ∀ i, ‖x i‖^2 ≤ X) (hy : ∀ i, ‖y i‖^2 ≤ Y)
    (hX : 0 ≤ X) (hY : 0 < Y)
    (hk : radix m ^ k ≤ Fintype.card T) : (k*δ)^2 ≤ 64*X*Y := by
  let D : ℝ := k*δ
  have hD : 0 ≤ D := by unfold D; positivity
  change D^2 ≤ _
  rcases hD.eq_or_lt with h0|hp
  · rw [←h0,zero_pow (by decide : 2 ≠ 0)]
    positivity
  let t := Real.sqrt (8*Y/D)
  have ht : 0 < t := by unfold t; positivity
  have ht2 : t^2 = 8*Y/D := Real.sq_sqrt (by positivity)
  have hscaled : D ≤ 4*(t^2*X+(t^2)⁻¹*Y) := by
    refine energy_finite (fun i => t • x i) (fun i => t⁻¹ • y i) ?_ hm hd ?_ hk
    · intro i j hij
      simpa only [real_inner_smul_left,real_inner_smul_right,←mul_assoc,
        inv_mul_cancel₀ ht.ne',one_mul] using hs i j hij
    intro i
    rw [norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,
      sq_abs,sq_abs,inv_pow]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx i) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (hy i) (by positivity))
  have he : (t^2)⁻¹*Y = D/8 := by rw [ht2]; field_simp
  rw [he,ht2] at hscaled
  field_simp at hscaled
  linarith only [hscaled]
end QGCT.Factorization
