module

public import QGCT.Secret.QualifiedUniversal

/-!
# Reducing the uniform number of independent pad bits

If each participant belongs to at most j generating sets,
the total number of nonpivot memberships is at most
(m−1)j. Delete any one participant before summing incidence
counts. This deletes at most one membership per set.
-/

@[expose] public section

noncomputable section

namespace QGCT.Secret

open scoped Classical
open Cslib Finset

variable {α ι : Type*} {n j : ℕ}


namespace Qualified

variable {M : Set α → Prop} {T : ι → Set α}


variable [Fintype α] [Fintype ι]

omit [Fintype α] in
theorem load (T : ι → Set α) (i : α) :
    Fintype.card (Slots T i) = ∑ t, if i ∈ T t then 1 else 0 := by
  rw [Fintype.card_subtype,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]

theorem drop (T : ι → Set α) (a : α) :
    ∑ t, ((T t).toFinset.card - 1) ≤ ∑ i ∈ univ.erase a, Fintype.card (Slots T i) := by
  simp_rw [load]
  rw [sum_comm]
  apply sum_le_sum
  intro t _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  have he : ((univ.erase a).filter fun i => i ∈ T t) = (T t).toFinset.erase a := by
    ext i
    simp [and_comm]
  rw [he]
  by_cases ha : a ∈ (T t).toFinset
  · rw [card_erase_of_mem ha]
  rw [erase_eq_of_notMem ha]
  exact Nat.sub_le _ _

theorem budget (h : ∀ i, Fintype.card (Slots T i) ≤ j) :
    ∑ t, ((T t).toFinset.card - 1) ≤ (Fintype.card α - 1)*j := by
  cases isEmpty_or_nonempty α with
  | inl hem =>
    have h₀ (t : ι) : (T t).toFinset.card = 0 := by
      exact Nat.eq_zero_of_le_zero ((card_le_univ _).trans_eq Fintype.card_eq_zero)
    simp [h₀]
  | inr hn =>
    obtain ⟨a⟩ := hn
    apply ((drop T a).trans (sum_le_sum (fun i _ => h i))).trans
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul,Nat.cast_id]

theorem Generates.compact (h : Generates M T) (he : ¬ M ∅)
    (hj : ∀ i, Fintype.card (Slots T i) ≤ j) :
    Nonempty (Scheme M ((Fintype.card α - 1)*j+1) j) :=
  h.exists_scheme he (Nat.add_le_add_right (budget hj) _) hj

theorem compact (hm : Monotone M) (he : ¬ M ∅) :
    Nonempty (Scheme M ((Fintype.card α - 1)*middle (Fintype.card α-1)+1)
      (middle (Fintype.card α-1))) :=
  (generates hm).compact he (incidence M)

end Qualified

end QGCT.Secret