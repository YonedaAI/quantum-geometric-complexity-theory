module

public import QGCT.Quantum.NonlinearVisible

/-!
# A natural-number AM–GM estimate for finite information bounds
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Nonlinear

open scoped Classical

variable {α : Type}

private lemma pair_product {a b m : ℕ} (ha : m < a) (hb : b ≤ m) :
    a*b ≤ m*(a+b-m) := by
  have h : m ≤ a+b := by omega
  nlinarith only [Nat.mul_le_mul_left (a-m) hb, Nat.sub_add_cancel ha.le,
    Nat.sub_add_cancel h]

/-- Extract one factor at the target mean by transferring excess from
a large factor to a smaller one. This inductive proof stays in ℕ. -/
theorem mean_product (s : Finset α) (f : α → ℕ) (m : ℕ) (h : ∑ i ∈ s, f i ≤ s.card*m) :
    ∏ i ∈ s, f i ≤ m^s.card := by
  by_cases hb : ∀ i ∈ s, f i ≤ m
  · rw [← prod_const]
    exact prod_le_prod hb
  push Not at hb
  obtain ⟨a,ha,ea⟩ := hb
  have ht : ∃ b ∈ s, f b ≤ m := by
    by_contra! hn
    have e := sum_lt_sum_of_nonempty (f:=fun _ => m) ⟨a,ha⟩ hn
    rw [sum_const,smul_eq_mul] at e
    exact e.not_ge h
  obtain ⟨b,hb,eb⟩ := ht
  have ne : b ≠ a := fun e => ea.not_ge (e ▸ eb)
  let t := s.erase a
  have hbt : b ∈ t := mem_erase.mpr ⟨ne,hb⟩
  have hst : s.card = t.card+1 := (card_erase_add_one ha).symm
  let g (i : α) := if i = b then f a + f b - m else f i
  have ge (i) (hi : i ∈ t.erase b) : g i = f i := ite_eq_right (mem_erase.mp hi).1
  have gb : g b = f a + f b - m := ite_eq_left rfl
  have hsum : ∑ i ∈ t, g i ≤ t.card*m := by
    rw [← add_sum_erase _ g hbt,gb,sum_congr rfl ge]
    rw [← add_sum_erase _ f ha,hst,add_mul,one_mul] at h
    change f a + (∑ i ∈ t, f i) ≤ _ at h
    rw [← add_sum_erase _ f hbt] at h
    change (f a + f b - m) + (∑ i ∈ t.erase b, f i) ≤ t.card*m
    omega
  have hi := mean_product t g m hsum
  rw [← mul_prod_erase _ g hbt,gb,prod_congr rfl ge] at hi
  rw [← mul_prod_erase _ f ha,hst,pow_succ']
  change f a * (∏ i ∈ t, f i) ≤ _
  rw [← mul_prod_erase _ f hbt,← mul_assoc]
  exact (Nat.mul_le_mul_right _ (pair_product ea eb)).trans
    ((mul_assoc _ _ _).le.trans (Nat.mul_le_mul_left _ hi))
termination_by s.card
decreasing_by exact card_erase_lt_of_mem ha


end QGCT.Quantum.Nonlinear
