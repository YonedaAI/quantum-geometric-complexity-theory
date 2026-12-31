module

public import QGCT.Factorization.Bound

/-!
# Half of the coordinates have at most twice the mean energy
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Factorization

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {T : Type*} [Fintype T]

theorem select (f : T → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∃ s : Finset T, Fintype.card T ≤ 2*s.card ∧
      ∀ i ∈ s, (Fintype.card T:ℝ) * f i ≤ 2 * ∑ j, f j := by
  let s := univ.filter fun i => (Fintype.card T:ℝ) * f i ≤ 2 * ∑ j, f j
  refine ⟨s,?_,fun _ h => (mem_filter.mp h).2⟩
  by_contra! h
  have hp : sᶜ.Nonempty := by
    rw [←card_pos,card_compl]
    omega
  have hlt : ∑ _i ∈ sᶜ, (2:ℝ) * ∑ j, f j <
      ∑ i ∈ sᶜ, (Fintype.card T:ℝ) * f i := by
    apply sum_lt_sum_of_nonempty hp
    intro i hi
    exact lt_of_not_ge (fun h' => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ i,h'⟩))
  rw [sum_const,nsmul_eq_mul,←Finset.mul_sum,←mul_assoc] at hlt
  have hle : (Fintype.card T:ℝ) ≤ (sᶜ.card:ℝ)*2 := by
    exact_mod_cast (show Fintype.card T ≤ sᶜ.card * 2 by rw [card_compl]; omega)
  exact hlt.not_ge (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)) (by positivity)
      |>.trans (mul_le_mul_of_nonneg_right hle (sum_nonneg fun i _ => hf i)))
end QGCT.Factorization
