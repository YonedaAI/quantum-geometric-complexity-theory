module

public import QGCT.Generation.Budget
public import QGCT.Generation.Center

/-!
# Priced motions and reflections

The function dist gives the exact cost to reach a group element
using the available steps. A reflection can replace its projector
at the same price.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Matrix Finset

namespace QGCT.Generation

structure Travel (G α : Type*) [AddCommGroup G] where
  move : α → G
  cost : α → ℕ
  dist : G → ℕ
  zero : dist 0 = 0
  triangle : ∀ i j, dist (move i + j) ≤ cost i + dist j
  path : ∀ i, ∃ l : List α, (l.map move).sum = i ∧ spend cost l = dist i

namespace Table

variable {G W : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype W] [DecidableEq W] (T : Table G W)
variable {α : Type*} (D : Travel G α) (b : ℕ)

def act (P : Matrix W W ℂ) : Option α → Matrix W W ℂ
  | .none => P
  | .some x => T.flow (D.move x)

def charge : Option α → ℕ
  | .none => b
  | .some x => D.cost x

def room (d : ℕ) := budget (T.act D T.pin) (charge D b) d

def mirror := 1 - T.pin - T.pin

def lab (d : ℕ) := budget (T.act D T.mirror) (charge D b) d

theorem same (d : ℕ) : T.lab D b d = T.room D b d := by
  apply le_antisymm
  · apply simulate
    rintro (_|x)
    · have hp : T.pin ∈ T.room D b b := step (T.act D T.pin) (charge D b) none
      exact Submodule.sub_mem _ (Submodule.sub_mem _ (identity _ _ _) hp) hp
    exact step _ _ (some x)
  apply simulate
  rintro (_|x)
  · have hr : T.mirror ∈ T.lab D b b := step (T.act D T.mirror) (charge D b) none
    have hm : (1/2 : ℂ) • (1 - T.mirror) = T.pin := by
      rw [mirror,show (1 : Matrix W W ℂ) - (1 - T.pin - T.pin) = T.pin + T.pin by abel,
        ← two_smul ℂ,smul_smul]
      norm_num
    change T.pin ∈ T.lab D b b
    rw [← hm]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (identity _ _ _) hr)
  exact step _ _ (some x)

theorem unmarked (l : List α) :
    run (T.act D T.pin) (l.map some) = T.flow (l.map D.move).sum ∧
    spend (charge D b) (l.map some) = spend D.cost l := by
  induction l with
  | nil => simp [run,spend,T.zero]
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,T.add]
    exact ⟨congrArg (T.flow (D.move a) * ·) ih.1,congrArg (D.cost a + ·) ih.2⟩

theorem reach (i : G) : T.flow i ∈ T.room D b (D.dist i) := by
  obtain ⟨l,rfl,hl⟩ := D.path i
  have h := T.unmarked D b l
  rw [← h.1]
  exact word _ (h.2.trans hl).le

theorem available (i j : G) : T.cell i j ∈ T.room D b (D.dist i + b + D.dist j) :=
  compose (compose (T.reach D b i) (step _ _ (none : Option α))) (T.reach D b j)

end Table
end QGCT.Generation
