module

public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith

/-!
# Elementary squares and diminishing returns for integral set functions
-/

@[expose] public section
open scoped Classical
open Finset

namespace QGCT.Balance

variable {X : Type*} [DecidableEq X]

structure Squares (v : Finset X → ℕ) : Prop where
  grow (s x) : v s ≤ v (insert x s)
  cross (s) {x y} : x ∉ s → y ∉ s → x ≠ y →
    v s + v (insert x (insert y s)) ≤ v (insert x s) + v (insert y s)

namespace Squares

variable {v : Finset X → ℕ} (h : Squares v)
include h

theorem join (s t : Finset X) : v s ≤ v (s ∪ t) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert x t _ ih =>
    rw [union_insert]
    exact ih.trans (h.grow _ _)

theorem mono : Monotone v := by
  intro s t hst
  simpa only [union_eq_right.mpr hst] using h.join s t

theorem cross_all (s : Finset X) (x y : X) :
    v s + v (insert x (insert y s)) ≤ v (insert x s) + v (insert y s) := by
  by_cases hx : x ∈ s
  · rw [insert_eq_of_mem hx, insert_eq_of_mem (mem_insert_of_mem hx)]
  by_cases hy : y ∈ s
  · rw [insert_eq_of_mem hy, add_comm]
  by_cases he : x = y
  · subst y
    rw [insert_idem]
    exact Nat.add_le_add_right (h.grow _ _) _
  exact h.cross s hx hy he

theorem diminish_join (s t : Finset X) (x : X) :
    v s + v (insert x (s ∪ t)) ≤ v (insert x s) + v (s ∪ t) := by
  induction t using Finset.induction_on with
  | empty => simp [add_comm]
  | @insert y t _ ih =>
    rw [union_insert]
    have := h.cross_all (s ∪ t) x y
    omega

theorem diminish {s t : Finset X} (hst : s ⊆ t) (x : X) :
    v s + v (insert x t) ≤ v (insert x s) + v t := by
  simpa only [union_eq_right.mpr hst] using h.diminish_join s t x

theorem extend {s t : Finset X} (hst : s ⊆ t) (u : Finset X) :
    v s + v (t ∪ u) ≤ v (s ∪ u) + v t := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert x u _ ih =>
    rw [union_insert, union_insert]
    have := h.diminish (union_subset_union hst (Subset.refl u)) x
    omega

theorem submodular (s t : Finset X) : v (s ∪ t) + v (s ∩ t) ≤ v s + v t := by
  have h' := h.extend (show s ∩ t ⊆ s from inter_subset_left) t
  rw [union_eq_right.mpr inter_subset_right] at h'
  omega

end Squares

/-- Capping an increasing elementary square preserves its inequality. -/
theorem cap_square {a b c d R : ℕ} (hab : a ≤ b) (hac : a ≤ c) (h : a+d ≤ b+c) :
    min R a + min R d ≤ min R b + min R c := by omega

end QGCT.Balance
