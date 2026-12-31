module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Linarith

/-!
# Deterministic coverage of large neighborhoods

Pay k for each column selected and one per row still uncovered.
At an optimum each column meets at most k uncovered rows. A second
count then bounds the number of uncovered rows of degree at least k².
No probability measure or logarithmic union bound is required.
-/

@[expose] public section

open Finset

namespace QGCT.Quantum.Scope

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

def missed (N : α → Finset β) (T : Finset β) :=
  univ.filter fun i => Disjoint (N i) T

theorem sparse_cover (N : α → Finset β) {k : ℕ} (hk : 0 < k) :
    ∃ (T : Finset β) (D : Finset α),
      k*(T.card+D.card) ≤ Fintype.card α + Fintype.card β ∧
      ∀ i ∉ D, Disjoint (N i) T → (N i).card < k*k := by
  classical
  let score := fun T => k*T.card + (missed N T).card
  obtain ⟨T,_,hmin⟩ := exists_min_image univ score ⟨∅,mem_univ _⟩
  let U := missed N T
  let D := U.filter fun i => k*k ≤ (N i).card
  have ht : k*T.card ≤ Fintype.card α := by
    apply (Nat.le_add_right _ (missed N T).card).trans
    simpa [score,missed] using hmin ∅ (mem_univ _)
  have hrow (b : β) : (U.filter fun i => b ∈ N i).card ≤ k := by
    have sub : missed N (insert b T) ∪ (U.filter fun i => b ∈ N i) ⊆ U := by
      intro i hi
      rcases mem_union.mp hi with hi | hi
      · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.mono_right (subset_insert _ _)⟩
      exact (mem_filter.mp hi).1
    have dis : Disjoint (missed N (insert b T)) (U.filter fun i => b ∈ N i) :=
      disjoint_left.mpr fun _ hi hj => disjoint_left.mp (mem_filter.mp hi).2
        (mem_filter.mp hj).2 (mem_insert_self _ _)
    have h := card_le_card sub
    rw [card_union_of_disjoint dis] at h
    have h' : k*T.card + U.card ≤ k*(insert b T).card + (missed N (insert b T)).card :=
      hmin _ (mem_univ _)
    have h'' := Nat.mul_le_mul_left k (card_insert_le b T)
    rw [Nat.mul_add,Nat.mul_one] at h''
    omega
  have hu : (∑ i ∈ U, (N i).card) ≤ Fintype.card β * k := by
    have he (i) : (N i).card = ∑ b, if b ∈ N i then 1 else 0 := by
      rw [← card_filter]; simp
    simp_rw [he]
    rw [sum_comm]
    have h := sum_le_sum (s:=univ) (fun b _ => hrow b)
    simpa only [card_filter,sum_const,card_univ,smul_eq_mul] using h
  have hd : k*D.card ≤ Fintype.card β := by
    have hh : D.card * (k*k) ≤ ∑ i ∈ U, (N i).card := by
      rw [← smul_eq_mul,← sum_const]
      exact (sum_le_sum (fun i hi => (mem_filter.mp (show i ∈ D from hi)).2)).trans
        (sum_le_sum_of_subset (filter_subset _ _))
    apply Nat.le_of_mul_le_mul_right _ hk
    rw [Nat.mul_comm k D.card,Nat.mul_assoc]
    exact hh.trans hu
  refine ⟨T,D,by rw [Nat.mul_add]; exact Nat.add_le_add ht hd,?_⟩
  intro i hi h
  exact lt_of_not_ge (fun hc => hi (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,hc⟩))

end QGCT.Quantum.Scope
