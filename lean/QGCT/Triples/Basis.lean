module

public import QGCT.Triples.Assignment
public import QGCT.Triples.Lengths

/-!
# A constant-weight triangle on three literal signs
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Triples

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Consistency.Width
open QGCT.Cycles.CloudGeometry (Edge)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}

/-- The first word has moved one true bit strictly to the right.
All other bits, including delimiters, are identical. -/
def Shift (x y : Word) :=
  ∃ u v w : Word, x = u ++ false :: (v ++ true :: w) ∧
    y = u ++ true :: (v ++ false :: w)

theorem Shift.left (h : Shift x y) (s : Word) : Shift (s ++ x) (s ++ y) := by
  obtain ⟨u,v,w,rfl,rfl⟩ := h
  exact ⟨s ++ u,v,w,by rw [List.append_assoc],by rw [List.append_assoc]⟩

theorem Shift.right (h : Shift x y) (s : Word) : Shift (x ++ s) (y ++ s) := by
  obtain ⟨u,v,w,rfl,rfl⟩ := h
  exact ⟨u,v,w ++ s,by simp,by simp⟩

theorem shift_join {x' y' : Word} (h : ∃ u v : Word,
    x = u ++ false :: v ∧ y = u ++ true :: v)
    (h' : ∃ s t : Word, x' = s ++ true :: t ∧ y' = s ++ false :: t) :
    Shift (x ++ x') (y ++ y') := by
  obtain ⟨u,v,rfl,rfl⟩ := h
  obtain ⟨s,t,rfl,rfl⟩ := h'
  exact ⟨u,v++s,t,by simp,by simp⟩
end QGCT.Triples
