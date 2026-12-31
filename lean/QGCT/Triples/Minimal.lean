module

public import QGCT.Triples.Window

/-!
# Deleting any one of the three permitted swaps destroys the criterion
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

def inspect (p : ℕ) (x : Word) := x.getD p false

theorem inspect_time (p : ℕ) : ComputableInPolyTime (inspect p) encBits encBool :=
  ComputableInPolyTime.bitsGetDWithInput ComputableInPolyTime.id'
    (ComputableInPolyTime.const _) _

theorem At.answers {p q : ℕ} (h : At p q x y) :
    inspect p x ≠ inspect p y ∧ inspect q x ≠ inspect q y := by
  obtain ⟨u,v,w,rfl,rfl,rfl,rfl⟩ := h
  have hh (s : Word) (b : Bool) (t : Word) : inspect s.length (s ++ b::t) = b := by
    simp [inspect,List.getD_eq_getElem?_getD]
  rw [hh,hh,show u ++ false :: (v ++ true :: w) = (u ++ false :: v) ++ true :: w by simp,
    show u ++ true :: (v ++ false :: w) = (u ++ true :: v) ++ false :: w by simp,
    show u.length+1+v.length = (u ++ false :: v).length by simp; omega]
  have eq : (u ++ false :: v).length = (u ++ true :: v).length := by simp
  rw [hh,eq,hh]
  decide

def Allowed (E : ℕ → ℕ → Prop) (x y : Word) :=
  (E 7 15 ∧ At 7 15 x y) ∨ (E 15 23 ∧ At 15 23 x y) ∨ (E 7 23 ∧ At 7 23 x y)

theorem minimal (E : ℕ → ℕ → Prop) :
    (∀ f, ComputableInPolyTime f encBits encBool → ∃ x y, Allowed E x y ∧ Match f x y) ↔
    P encBits ≠ NP encBits ∧ E 7 15 ∧ E 15 23 ∧ E 7 23 := by
  constructor
  · intro h
    refine ⟨obstruction h,?_,?_,?_⟩
    · obtain ⟨x,y,hxy,_,_,he⟩ := h _ (inspect_time 23)
      rcases hxy with h|h|h
      · exact h.1
      · exact (h.2.answers.2 he).elim
      exact (h.2.answers.2 he).elim
    · obtain ⟨x,y,hxy,_,_,he⟩ := h _ (inspect_time 7)
      rcases hxy with h|h|h
      · exact (h.2.answers.1 he).elim
      · exact h.1
      exact (h.2.answers.1 he).elim
    obtain ⟨x,y,hxy,_,_,he⟩ := h _ (inspect_time 15)
    rcases hxy with h|h|h
    · exact (h.2.answers.2 he).elim
    · exact (h.2.answers.1 he).elim
    exact h.1
  rintro ⟨h,h₁,h₂,h₃⟩ f hf
  simpa only [Allowed,h₁,h₂,h₃,true_and,Window] using three_sites.mp h f hf
end QGCT.Triples
