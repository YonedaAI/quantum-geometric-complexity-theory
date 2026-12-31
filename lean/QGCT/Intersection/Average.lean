module

public import QGCT.Contextual.Trace
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Uniform averages of self-adjoint operators
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Intersection

open Contextual

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {P Q D M S : End 𝕜 H} {δ η : ℝ}

variable {I : Type*} [Fintype I]

def bary (f : I → End 𝕜 H) := (((Fintype.card I : ℝ)⁻¹ : ℝ) : 𝕜) • ∑ i, f i

theorem bary_left (f : I → End 𝕜 H) (A : End 𝕜 H) :
    bary f * A = bary (fun i => f i * A) := by simp only [bary, smul_mul_assoc, sum_mul]

theorem bary_right (A : End 𝕜 H) (f : I → End 𝕜 H) :
    A * bary f = bary (fun i => A * f i) := by simp only [bary, mul_smul_comm, mul_sum]

theorem tr_bary (f : I → End 𝕜 H) : tr (bary f) = 𝔼 i, tr (f i) := by
  rw [bary, tr_smul, tr_sum, expect_eq_sum_div_card, card_univ, div_eq_inv_mul]

theorem bary_symm {f : I → End 𝕜 H} (hf : ∀ i, (f i).IsSymmetric) :
    (bary f).IsSymmetric := by
  apply LinearMap.IsSymmetric.smul (by simp)
  intro x y
  simp only [LinearMap.sum_apply, sum_inner, inner_sum]
  exact sum_congr rfl fun i _ => hf i x y

theorem tr_energy [FiniteDimensional 𝕜 H] (hp : P.IsSymmetric) : 0 ≤ tr (P * P) := by
  rw [tr_sq hp]
  exact sum_nonneg fun _ _ => sq_nonneg _
end QGCT.Intersection
