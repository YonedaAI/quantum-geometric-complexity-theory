module

public import QGCT.Deletion.Executable

/-!
# When one recorded check per word certifies an entire partial table
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

variable {x y z : Word} {F : Set Word} {D : Set Word}

/-- Either repeat a unit-clause test or choose one genuine fork. -/
def Valid (x y z : Word) := (y = x ∧ z = x ∧ Thin x) ∨ Split x y z

def Covered (F D : Set Word) := ∀ x ∈ D,
  ∃ y ∈ D, ∃ z ∈ D, Valid x y z ∧ ¬ Fails F x y z

theorem Covered.correct (h : Covered F D) {x : Word} (hx : x ∈ D) : Right F x := by
  obtain ⟨y,hy,z,hz,ha,hb⟩ := h x hx
  rcases ha with ⟨rfl,rfl,ht⟩ | hs
  · exact Iff.trans (not_not.mp (fun he => hb (Or.inl ⟨rfl,rfl,ht,he⟩))) ht.correct.symm
  have hl := Covered.correct h hy
  have hr := Covered.correct h hz
  have he : x ∈ F ↔ y ∈ F ∨ z ∈ F := not_not.mp (fun he => hb (Or.inr ⟨hs,he⟩))
  exact (he.trans (or_congr hl hr)).trans hs.correct.symm
termination_by x.length
decreasing_by
  · exact hs.1.length
  exact hs.2.1.length

theorem valid_of_length (x : Word) :
    ∃ y z : Word, y.length ≤ x.length ∧ z.length ≤ x.length ∧ Valid x y z := by
  by_cases ht : Thin x
  · exact ⟨x,x,le_rfl,le_rfl,Or.inl ⟨rfl,rfl,ht⟩⟩
  obtain ⟨y,z,hs⟩ := split_exists ht
  exact ⟨y,z,hs.1.length.le,hs.2.1.length.le,Or.inr hs⟩

theorem chosen (m : ℕ) (l r : Word → Word)
    (hc : ∀ x : Word, x.length ≤ m → Valid x (l x) (r x)) :
    (∀ x : Word, x.length ≤ m → Right F x) ↔
      ∀ x : Word, x.length ≤ m → ¬ Fails F x (l x) (r x) := by
  refine ⟨fun h x hx he => no_failure h hx he.detect,?_⟩
  intro h
  suffices Covered F {x | x.length ≤ m} from fun _ hx => this.correct hx
  intro x hx
  have hv := hc x hx
  have hl : (l x).length ≤ x.length ∧ (r x).length ≤ x.length := by
    rcases hv with ⟨h1,h2,_⟩ | hs
    · simp [h1,h2]
    exact ⟨hs.1.length.le,hs.2.1.length.le⟩
  exact ⟨_,hl.1.trans hx,_,hl.2.trans hx,hv,h x hx⟩
end QGCT.Deletion
