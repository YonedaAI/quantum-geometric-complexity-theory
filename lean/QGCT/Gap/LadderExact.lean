module

public import QGCT.Gap.LadderLower

/-!
# Exact attainment of the ladder recurrence

Take a minimum old cover with enough copies of the old boundary. Add
r copies each of X and Y and N−r of H, where r is the new root count.
This produces every required multiplicity at the lower-bound cost.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n k N : ℕ} {F : Family n} {D : Pair n} {u : Pairs n}

namespace Gadget

variable (g : Gadget n)

def grow (u : Pairs n) (N r : ℕ) : Pairs n :=
  u + r • {g.X} + r • {g.Y} + (N-r) • {g.H}

theorem grow_card (u : Pairs n) {r : ℕ} (hr : r ≤ N) :
    (g.grow u N r).card = u.card + N + r := by
  simp [grow]
  omega

theorem grow_root (u : Pairs n) (N r : ℕ) : r ≤ (g.grow u N r).count g.X := by
  simp only [grow,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,
    ite_true,mul_one]
  omega

theorem grow_covers (hu : Covers F N u) (r : ℕ) (hr : N ≤ 2*r + u.count g.start) :
    Covers (g.attach F) N (g.grow u N r) := by
  intro T ht
  simp only [attach,mem_insert] at ht
  simp only [grow,multiplicity_add,multiplicity_many,multiplicity_one]
  rcases ht with rfl | rfl | rfl | ht
  · rw [ite_eq_left g.X_A,ite_eq_left g.Y_A,g.crop_A,crop,Multiset.count_filter,
      ite_eq_left g.old_start]
    omega
  · rw [ite_eq_left g.X_B,ite_eq_left g.H_B]
    omega
  · rw [ite_eq_left g.Y_C,ite_eq_left g.H_C]
    omega
  have h := hu T ht
  omega

end Gadget

theorem Ladder.upper (h : Ladder k F D) (N : ℕ) :
    ∃ u, Covers F N u ∧ u.card = pairBudget N k ∧ rootCount N k ≤ u.count D := by
  induction h with
  | base D => exact ⟨0,by simp [Covers],by simp [pairBudget],by simp [rootCount]⟩
  | @step k F g _ _ ih =>
    obtain ⟨u,hu,he,hb⟩ := ih
    let r := rootCount N (k+1)
    have hr : N ≤ 2*r + u.count g.start := by
      unfold r
      rw [rootCount]
      omega
    refine ⟨_,g.grow_covers hu r hr,?_,g.grow_root _ _ _⟩
    rw [g.grow_card u (rootCount_le N (k+1)),he,pairBudget]

theorem Ladder.integer_cost (h : Ladder k F D) (N : ℕ) :
    integerCost F N = pairBudget N k := by
  obtain ⟨u,hu,he,_⟩ := h.upper N
  obtain ⟨v,hv,hv'⟩ := integer_attained F N
  exact le_antisymm (hu.integer_upper.trans he.le) ((h.lower hv).1.trans hv'.le)

def ladderCost (k N : ℕ) := N * (3*k) + pairBudget N k

theorem Ladder.batch (h : Ladder k F D) (N : ℕ) :
    batchCost (outputs F) N = ladderCost k N := by
  rw [integer_exact,h.card,h.integer_cost,ladderCost]

theorem one_root (k : ℕ) : rootCount 1 k = k % 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rootCount,ih]
    omega

theorem one_budget (k : ℕ) : pairBudget 1 k = k + (k+1)/2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pairBudget,ih,one_root]
    omega

theorem Ladder.cost (h : Ladder k F D) : poolCost (outputs F) = 4*k + (k+1)/2 := by
  rw [ordinary_exact,h.card,h.integer_cost,one_budget]
  omega

end QGCT.Gap.Cover
