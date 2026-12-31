module

public import QGCT.Deletion.Local

/-!
# A shortest mistake always violates a local equation
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

variable {x y z : Word} {F : Set Word} {m : ℕ}

def Right (F : Set Word) (x : Word) := x ∈ F ↔ x ∈ sat.language
def Detects (F : Set Word) (x : Word) :=
  (Thin x ∧ ¬(x ∈ F ↔ leaf x = true)) ∨
  ∃ y z, Split x y z ∧ ¬(x ∈ F ↔ y ∈ F ∨ z ∈ F)

theorem detects : Detects F x ↔ ¬Local F x := by
  simp only [Local,Detects,not_and_or,not_forall,exists_prop]

theorem descend (h : ¬Right F x) (hl : Local F x) :
    ∃ y, Cut x y ∧ ¬Right F y ∧ (y ∈ F ↔ x ∈ F) := by
  have hu : ¬Thin x := fun ht => h ((hl.1 ht).trans ht.correct.symm)
  obtain ⟨y,z,hs⟩ := split_exists hu
  have hh := hl.2 y z hs
  have he := hs.correct
  suffices a : (¬Right F y ∧ (y ∈ F ↔ x ∈ F)) ∨ (¬Right F z ∧ (z ∈ F ↔ x ∈ F)) by
    exact a.elim (fun hy => ⟨_,hs.1,hy⟩) (fun hz => ⟨_,hs.2.1,hz⟩)
  unfold Right at *
  tauto

theorem shortest (h : ¬Right F x) (hs : ∀ y : Word, y.length < x.length → Right F y) :
    Detects F x := by
  rw [detects]
  intro hl
  obtain ⟨y,hy,he,_⟩ := descend h hl
  exact he (hs y hy.length)

theorem propagate {x : Word} (h : ¬Right F x) :
    ∃ y : Word, y.Sublist x ∧ ¬Right F y ∧ (y ∈ F ↔ x ∈ F) ∧ Detects F y := by
  by_cases hd : Detects F x
  · exact ⟨x,List.Sublist.refl _,h,Iff.rfl,hd⟩
  have hl := not_not.mp (mt detects.mpr hd)
  obtain ⟨y,hy,he,hf⟩ := descend h hl
  obtain ⟨z,hz,hm,ha,hb⟩ := propagate he
  exact ⟨z,hz.trans hy.sublist,hm,ha.trans hf,hb⟩
termination_by x.length
decreasing_by exact hy.length

theorem no_failure (h : ∀ z : Word, z.length ≤ m → Right F z)
    (hx : x.length ≤ m) : ¬Detects F x := by
  have hh := h x hx
  rw [detects,not_not]
  refine ⟨fun ht => hh.trans ht.correct,fun y z hs => ?_⟩
  exact (hh.trans hs.correct).trans
    (or_congr (h y (hs.1.length.le.trans hx)).symm (h z (hs.2.1.length.le.trans hx)).symm)

theorem exact_at (F : Set Word) (m : ℕ) :
    (∀ x : Word, x.length ≤ m → Right F x) ↔
      ∀ x : Word, x.length ≤ m → ¬Detects F x := by
  refine ⟨fun h _ hx => no_failure h hx,?_⟩
  intro h x hx
  by_contra he
  obtain ⟨y,hy,_,_,hh⟩ := propagate he
  exact h y (hy.length_le.trans hx) hh
end QGCT.Deletion
