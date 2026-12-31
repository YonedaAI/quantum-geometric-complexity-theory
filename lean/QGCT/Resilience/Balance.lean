module

public import QGCT.Resilience.Coordinates
public import QGCT.Langlands.ArithmeticOmission

/-!
# When exact cancellation forces every sign product with equal weight
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Resilience

open Matrix QGCT.Holography
open scoped ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
variable {A W I J E : Type*} [Fintype A] [Fintype W] [Fintype I] [Fintype E]

open Langlands.Arithmetic
variable [Fintype J] [DecidableEq J] {F : J → I → Bool} {w : Finset J → ℂ}

/-- Exact off-diagonal cancellation for a weighted sample of products. -/
def Balanced (F : J → I → Bool) (w : Finset J → ℂ) : Prop :=
  ∀ i j, i ≠ j → ∑ S, w S * (sign F S i * sign F S j) = 0

/-- Every nontrivial character is a quotient of two columns. -/
def Covers (F : J → I → Bool) : Prop :=
  ∀ T : Finset J, T ≠ ∅ → ∃ i j, i ≠ j ∧
    ∀ S : Finset J, sign F S i * sign F S j = walsh (subsetBits T) S

omit [Fintype I] in
theorem moments (h : Covers F) (hw : Balanced F w) (T : Finset J) :
    ∑ S, w S * walsh (subsetBits S) T = if T = ∅ then ∑ S, w S else 0 := by
  by_cases ht : T = ∅
  · subst T
    simp [walsh]
  obtain ⟨i,j,hij,hc⟩ := h T ht
  rw [ite_eq_right ht,←hw i j hij]
  exact sum_congr rfl fun S _ => by rw [hc,walsh_subsetBits]

omit [Fintype I] in
theorem uniform (h : Covers F) (hw : Balanced F w) (R : Finset J) :
    (2:ℂ) ^ Fintype.card J * w R = ∑ S, w S := by
  have orth (S : Finset J) :
      ∑ T : Finset J, walsh (subsetBits S) T * walsh (subsetBits R) T =
        if S = R then (2:ℂ)^Fintype.card J else 0 := by
    simpa only [powerset_univ,card_univ,mem_univ,forall_const,
      ←funext_iff,subsetBits.injective.eq_iff] using
        walsh_orthogonality (subsetBits S) (subsetBits R) univ
  have he : (∑ T, (∑ S, w S * walsh (subsetBits S) T) * walsh (subsetBits R) T) =
      ∑ S, w S := by
    simp [moments h hw,ite_mul,show walsh (subsetBits R) ∅ = 1 by simp [walsh]]
  simp only [Finset.sum_mul,mul_assoc] at he
  rw [sum_comm] at he
  simp only [←Finset.mul_sum,orth,mul_ite,mul_zero] at he
  simpa [mul_comm] using he

omit [Fintype I] in
theorem every_product (h : Covers F) (hw : Balanced F w) (hm : ∑ S, w S ≠ 0) :
    ∀ R, w R ≠ 0 := by
  intro R hz
  exact hm (by rw [←uniform h hw R,hz,mul_zero])
end QGCT.Resilience
