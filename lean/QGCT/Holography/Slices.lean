module

public import QGCT.Holography.Algebra
public import QGCT.TensorPricing.GraphOptimal

/-!
# A reconstructing boundary has full capacity on every nonzero slice
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Holography

open Matrix
open scoped ComplexConjugate
variable {I A E : Type*} [Fintype I] [DecidableEq I] [Fintype A]
variable {V : E → Matrix A I ℂ} {X Y : Matrix I I ℂ}

/-- Every nonzero slice is already injective. The same boundary
operators serve *all* slices, including the one conditioned on here. -/
theorem Reconstructs.left_inverse (h : Reconstructs V) {e : E} (he : V e ≠ 0) :
    ∃ L : Matrix I A ℂ, L * V e = 1 := by
  obtain ⟨a,i,hi⟩ : ∃ a i, V e a i ≠ 0 := by
    by_contra! hn
    exact he (Matrix.ext hn)
  have hop (j : I) : ∃ B : Matrix A A ℂ,
      B * V e = V e * Matrix.single i j (V e a i)⁻¹ := by
    obtain ⟨B,hB⟩ := h (Matrix.single i j (V e a i)⁻¹)
    exact ⟨B,hB e⟩
  choose B hb using hop
  refine ⟨Matrix.of fun j k => B j a k, ?_⟩
  ext j k
  change (B j * V e) a k = _
  rw [hb,Matrix.one_apply]
  by_cases h : j = k
  · subst k
    rw [mul_single_apply_same,mul_inv_cancel₀ hi,ite_eq_left rfl]
  rw [mul_single_apply_of_ne _ _ _ _ _ (Ne.symm h),ite_eq_right h]

theorem Reconstructs.rank (h : Reconstructs V) {e : E} (he : V e ≠ 0) :
    (V e).rank = Fintype.card I := by
  obtain ⟨L,hL⟩ := h.left_inverse he
  apply le_antisymm (rank_le_card_width _)
  simpa only [hL,rank_one] using rank_mul_le_right L (V e)

theorem Reconstructs.capacity (h : Reconstructs V) (hv : V ≠ 0) :
    Fintype.card I ≤ Fintype.card A := by
  obtain ⟨e,he⟩ : ∃ e, V e ≠ 0 := by
    by_contra! hn
    exact hv (funext hn)
  rw [←h.rank he]
  exact rank_le_card_height _

open QGCT.TensorPricing

theorem Reconstructs.price {P : Type*} [PseudoMetricSpace P] (h : Reconstructs V)
    {e : E} (he : V e ≠ 0) (x y : P) :
    IsLeast (networkPrices x y (V e)) (dist x y * bits (Fintype.card I)) := by
  simpa only [twoSitePrice,h.rank he] using optimal_networkPrice x y (V e)
end QGCT.Holography
