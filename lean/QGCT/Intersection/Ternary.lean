module

public import QGCT.Intersection.Transversal

/-!
# Transversals with one switched common point
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Intersection

variable {X I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u v w : H}

namespace Wheel
variable {J : Type*} [DecidableEq J]

def step (b : Bool) : Fin 3 := if b then 1 else 2
def jumps (x : J → Bool) (j : J) := step (x j)
def pulse (i : J) (b : Bool) : J → Fin 3 := Function.update 0 i (step b)

theorem nonzero (b : Bool) : step b ≠ 0 := by cases b <;> decide
theorem distinct (b : Bool) : step (!b) ≠ step b := by cases b <;> decide

variable (w : J → Fin 3) (i : J)

def left (x : J → Bool) := graph (w + jumps x)
def right (b : Bool) := graph (w + pulse i b)
def point (b : Bool) : Set (J × Fin 3) := {(i,w i + step b)}

theorem meet (x : J → Bool) : left w x ∩ right w i (x i) = point w i (x i) := by
  ext ⟨j,k⟩
  by_cases he : j = i
  · subst j
    simp [left,right,point,graph,jumps,pulse,eq_comm]
  simp only [left,right,point,graph, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_singleton_iff,Prod.mk.injEq,he,false_and,iff_false,
    Pi.add_apply,jumps,pulse,Function.update_of_ne he,Pi.zero_apply,add_zero]
  rintro ⟨ha,hb⟩
  exact nonzero (x j) (add_left_cancel ((ha.trans hb.symm).trans (add_zero (w j)).symm))

theorem flipped (b : Bool) (x : J → Bool) :
    left w (Function.update x i (!b)) ∩ right w i b = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro ⟨j,k⟩ ⟨ha,hb⟩
  have he : step (Function.update x i (!b) j) = pulse i b j :=
    add_left_cancel (show w j + step (Function.update x i (!b) j) = w j + pulse i b j
      from Eq.trans ha (Eq.symm hb))
  by_cases hij : j = i
  · subst j
    simp only [Function.update_self,pulse] at he
    exact distinct b he
  simp only [pulse,Function.update_of_ne hij,Pi.zero_apply] at he
  exact nonzero _ he

omit [DecidableEq J] in
theorem contained (x : J → Bool) : point w i (x i) ⊆ left w x := by
  rw [point,Set.singleton_subset_iff]; rfl

theorem in_right (b : Bool) : point w i b ⊆ right w i b := by
  simp [point,right,graph,pulse]

theorem flipped_point (b : Bool) (x : J → Bool) :
    left w (Function.update x i (!b)) ∩ point w i b = ∅ :=
  Set.eq_empty_of_subset_empty
    ((Set.inter_subset_inter_right _ (in_right w i b)).trans (flipped w i b x).subset)

end Wheel
end QGCT.Intersection
