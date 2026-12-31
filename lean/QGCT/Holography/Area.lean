module

public import QGCT.Holography.Profiles

/-!
# An exact cut formula with coherent and classical sectors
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

open scoped ComplexOrder
open QGCT.TensorPricing

theorem Labels.blocks (h : Labels V) :
    (cut V)ᴴ * cut V = blockDiagonal (profile V) := by
  ext ⟨e,i⟩ ⟨f,j⟩
  rw [gram_entry,h.diagonal,blockDiagonal_apply]
  by_cases he : i = j
  · subst j
    simp
  simp [he]

variable [Fintype E]

theorem Labels.area (h : Labels V) :
    (cut V).rank = ∑ i, (profile V i).rank := by
  rw [← rank_conjTranspose_mul_self,h.blocks,Triangle.rank_blockDiagonal]

theorem Labels.price {P : Type*} [PseudoMetricSpace P] (h : Labels V) (x y : P) :
    IsLeast (networkPrices x y (cut V))
      (dist x y * bits (∑ i, (profile V i).rank)) := by
  simpa only [twoSitePrice,h.area] using optimal_networkPrice x y (cut V)

theorem Labels.coherent_area (h : Labels V) (hx : Recovers V X)
    (hne : ∀ i j, X i j ≠ 0) (i : I) :
    (cut V).rank = Fintype.card I * (profile V i).rank := by
  rw [h.area]
  have he (j : I) := h.permitted.mp hx j i (hne j i)
  simp only [he,sum_const,card_univ,smul_eq_mul]

theorem Labels.capacity (h : Labels V) (hx : Recovers V X)
    (hne : ∀ i j, X i j ≠ 0) (i : I) :
    Fintype.card I * (profile V i).rank ≤ Fintype.card A :=
  (h.coherent_area hx hne i).symm.trans_le (rank_le_card_height _)

theorem Labels.coherent_price {P : Type*} [PseudoMetricSpace P]
    (h : Labels V) (hx : Recovers V X) (hne : ∀ i j, X i j ≠ 0) (i : I) (x y : P) :
    IsLeast (networkPrices x y (cut V))
      (dist x y * bits (Fintype.card I * (profile V i).rank)) := by
  simpa only [twoSitePrice,h.coherent_area hx hne i] using optimal_networkPrice x y (cut V)
end QGCT.Holography
