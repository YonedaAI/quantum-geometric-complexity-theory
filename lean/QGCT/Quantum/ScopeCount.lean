module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Linarith

/-!
# Ordered collisions under sparse directed exclusions

Labels have ordered owners. If two earlier labels share an owner,
at least one must conflict with any later test. Each directed list
has bounded length, but its incoming degree can be arbitrary.
Counting the repeated labels alone removes a square-root loss.
-/

@[expose] public section

open Finset

namespace QGCT.Quantum.Scope

variable {α β : Type*} [DecidableEq α] [LinearOrder β]
    (L : Finset α) (r : α → β) (F : α → Finset α)

def repeated := L.filter fun i => ∃ j ∈ L, j ≠ i ∧ r j = r i

def prior (i : α) := L.filter fun j => r j < r i

def ties (i : α) := L.filter fun j => r j = r i

def bad (i : α) := L.filter fun j => j ∈ F i ∨ i ∈ F j

omit [DecidableEq α] in
lemma order_count :
    L.card * L.card = 2*(∑ i ∈ L, (prior L r i).card) + ∑ i ∈ L, (ties L r i).card := by
  unfold prior ties
  have h : (∑ i ∈ L, (L.filter fun j => r j < r i).card) =
      ∑ i ∈ L, (L.filter fun j => r i < r j).card := by
    simp only [card_filter]
    rw [sum_comm]
  rw [two_mul]
  conv_rhs => lhs; rhs; rw [h]
  rw [← sum_add_distrib,← sum_add_distrib,← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro i _
  simp only [card_filter]
  rw [← sum_add_distrib,← sum_add_distrib,card_eq_sum_ones]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy (r j) (r i) with h' | h' | h'
  · simp [h',not_lt.mpr h'.le,h'.ne]
  · simp [h']
  simp [h',not_lt.mpr h'.le,h'.ne']

lemma bad_count {d : ℕ} (hd : ∀ i ∈ L, (F i).card ≤ d) :
    (∑ i ∈ L, (bad L F i).card) ≤ 2*(L.card*d) := by
  have h (i) : (bad L F i).card ≤ (L.filter fun j => j ∈ F i).card +
      (L.filter fun j => i ∈ F j).card := by
    rw [bad,filter_or]
    exact card_union_le _ _
  have h₁ : (∑ i ∈ L, (L.filter fun j => j ∈ F i).card) ≤ L.card*d := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum (fun i hi => (card_le_card
      (show (L.filter fun j => j ∈ F i) ⊆ F i from fun _ h => (mem_filter.mp h).2)).trans (hd i hi))
  have h₂ : (∑ i ∈ L, (L.filter fun j => i ∈ F j).card) ≤ L.card*d := by
    simp only [card_filter] at h₁ ⊢
    rw [sum_comm]
    exact h₁
  refine (sum_le_sum fun i _ => h i).trans ?_
  rw [sum_add_distrib,two_mul]
  exact Nat.add_le_add h₁ h₂

theorem collision_bound {d w : ℕ} (hd : ∀ i ∈ L, (F i).card ≤ d)
    (hw : ∀ i ∈ L, (ties L r i).card ≤ w)
    (hc : ∀ i ∈ L, Set.InjOn r ↑(prior L r i \ bad L F i)) :
    L.card ≤ (L.image r).card + (8*d+w) := by
  let P := repeated L r
  have hs : P ⊆ L := filter_subset _ _
  have hout : (L \ P).card ≤ (L.image r).card := by
    have hi : Set.InjOn r ↑(L \ P) := by
      intro i hi j hj he
      by_contra h
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,
        j,(mem_sdiff.mp hj).1,Ne.symm h,he.symm⟩)
    rw [← card_image_of_injOn hi]
    exact card_le_card (image_mono r sdiff_subset)
  have hitter (i) (hi : i ∈ P) : (prior P r i).card ≤ 2*(bad P F i).card := by
    let T := prior P r i \ bad P F i
    have hT : T ⊆ prior L r i \ bad L F i := by
      intro j hj
      obtain ⟨hj₁,hj₂⟩ := mem_sdiff.mp hj
      obtain ⟨hjp,hlt⟩ := mem_filter.mp hj₁
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hs hjp,hlt⟩,fun h =>
        hj₂ (mem_filter.mpr ⟨hjp,(mem_filter.mp h).2⟩)⟩
    have hu := (hc i (hs hi)).mono (coe_subset.mpr hT)
    have him : T.image r ⊆ (bad P F i).image r := by
      intro t ht
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
      obtain ⟨hjp,hlt⟩ := mem_filter.mp (mem_sdiff.mp hj).1
      obtain ⟨hjL,k,hk,hne,he⟩ := mem_filter.mp hjp
      have hkp : k ∈ P := mem_filter.mpr ⟨hk,j,hjL,hne.symm,he.symm⟩
      refine mem_image.mpr ⟨k,?_,he⟩
      by_contra hn
      exact hne (hu (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hkp,he ▸ hlt⟩,hn⟩) hj he)
    have hcard : T.card ≤ (bad P F i).card := by
      rw [← card_image_of_injOn hu]
      exact (card_le_card him).trans card_image_le
    have hh := le_card_sdiff (bad P F i) (prior P r i)
    unfold T at hcard
    omega
  have h₁ := sum_le_sum (s:=P) (fun i hi => hitter i hi)
  rw [← mul_sum] at h₁
  have h₂ := bad_count P F (fun i hi => hd i (hs hi))
  have h₃ : (∑ i ∈ P, (ties P r i).card) ≤ P.card*w := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => (card_le_card (filter_subset_filter _ hs)).trans (hw i (hs hi))
  have h₄ : P.card ≤ 8*d+w := by
    by_cases hz : P.card = 0
    · omega
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
    linarith only [order_count P r,h₁,h₂,h₃]
  have h₅ := card_sdiff_add_card_eq_card hs
  omega

end QGCT.Quantum.Scope
