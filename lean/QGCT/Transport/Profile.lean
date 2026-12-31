module

public import QGCT.Transport.Reversible

/-!
# Simultaneous correction ranks and exact partial data
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Transport

open Matrix
variable {I J K Ω : Type*} [Fintype I] [DecidableEq I] [Field K]

variable {X Y : Ω → Matrix I I K} {R : GL I K}

/-- The inverse supplies the reverse system with no increase in rank. -/
theorem reverse_columns (U : GL I K) (S P : Matrix I J K) :
    fromRows (U.val*S-P) ((U⁻¹).val*P-S) =
      fromRows (1 : Matrix I I K) (-(U⁻¹).val) * (U.val*S-P) := by
  rw [fromRows_mul, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_sub,
    ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, neg_sub]

/-- Every collection of rank tolerances is realized by a single
intertwining isomorphism iff one pair of linear intertwiners meets all
the stacked rank tolerances. There is no restriction on the index set. -/
theorem profile [Infinite K] [Fintype J] {Λ : Type*} (hR : Intertwines X Y R.val)
    (S P : Λ → Matrix I J K) (r : Λ → ℕ) :
    (∃ U : GL I K, Intertwines X Y U.val ∧ ∀ i, (U.val * S i - P i).rank ≤ r i) ↔
    (∃ A B, Intertwines X Y A ∧ Intertwines Y X B ∧
      ∀ i, (fromRows (A * S i - P i) (B * P i - S i)).rank ≤ r i) := by
  constructor
  · rintro ⟨U,hu,h⟩
    refine ⟨U.val,(U⁻¹).val,hu,hu.inv,fun i => ?_⟩
    rw [reverse_columns]
    exact (rank_mul_le_right _ _).trans (h i)
  · rintro ⟨A,B,ha,hb,h⟩
    obtain ⟨U,T,hu,e⟩ := interpolate hR ha hb
    refine ⟨U,hu,fun i => ?_⟩
    rw [e]
    exact (rank_mul_le_right _ _).trans (h i)

/-- Prescribing the image of any (possibly dependent) list of vectors
requires only two independent systems of linear equations. -/
theorem prescribe [Infinite K] (hR : Intertwines X Y R.val) (S P : Matrix I J K) :
    (∃ U : GL I K, Intertwines X Y U.val ∧ U.val * S = P) ↔
    (∃ A, Intertwines X Y A ∧ A*S = P) ∧ (∃ B, Intertwines Y X B ∧ B*P = S) := by
  constructor
  · rintro ⟨U,hu,h⟩
    refine ⟨⟨_,hu,h⟩,⟨_,hu.inv,?_⟩⟩
    rw [← h, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  · rintro ⟨⟨A,ha,he⟩,⟨B,hb,hf⟩⟩
    obtain ⟨U,T,hu,e⟩ := interpolate hR ha hb
    refine ⟨U,hu,sub_eq_zero.mp ?_⟩
    rw [e,he,hf,sub_self,sub_self]
    have hz : fromRows (0 : Matrix I J K) (0 : Matrix I J K) = 0 := by
      ext (i | i) j <;> rfl
    rw [hz, Matrix.mul_zero]
end QGCT.Transport
