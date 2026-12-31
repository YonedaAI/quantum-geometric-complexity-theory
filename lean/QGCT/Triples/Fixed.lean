module

public import QGCT.Triples.Location

/-!
# The only changing coordinates are 8, 16 and 24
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

/-- Ordered positions use zero-based indices. -/
def At (p q : ℕ) (x y : Word) :=
  ∃ u v w : Word, u.length = p ∧ u.length + 1 + v.length = q ∧
    x = u ++ false :: (v ++ true :: w) ∧ y = u ++ true :: (v ++ false :: w)

theorem At.shift {p q : ℕ} (h : At p q x y) : Shift x y := by
  obtain ⟨_,_,_,_,_,h⟩ := h
  exact ⟨_,_,_,h⟩

theorem At.right {p q : ℕ} (h : At p q x y) (s : Word) : At p q (x ++ s) (y ++ s) := by
  obtain ⟨u,v,w,hp,hq,rfl,rfl⟩ := h
  exact ⟨u,v,w++s,hp,hq,by simp,by simp⟩

namespace Front

def ones := List.replicate 7 true
def zeros := ones ++ [false]

theorem first : At 7 15 (startBits 2) (startBits 1) :=
  ⟨ones,ones,zeros,rfl,rfl,rfl,rfl⟩

theorem second : At 15 23 (startBits 4) (startBits 2) :=
  ⟨zeros ++ ones,ones,[],rfl,rfl,rfl,rfl⟩

theorem both : At 7 23 (startBits 4) (startBits 1) :=
  ⟨ones,zeros ++ ones,[],rfl,rfl,rfl,rfl⟩

theorem located (φ : Formula) (i : ℕ) :
    At 7 15 (word φ i true false) (word φ i false false) ∧
    At 15 23 (word φ i true true) (word φ i true false) ∧
    At 7 23 (word φ i true true) (word φ i false false) := by
  obtain ⟨s,h⟩ := location φ i
  simp only [h]
  exact ⟨first.right s,second.right s,both.right s⟩
end Front
end QGCT.Triples
