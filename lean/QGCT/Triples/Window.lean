module

public import QGCT.Triples.Extraction

/-!
# A separation criterion using only three fixed pairs of bit positions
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

variable {A : Test} {φ : Formula} {S : Finset ℕ}

theorem Slice.shift (C : Slice A f φ S) (i : ℕ) :
    Shift (reading A φ C.pos i) (reading A φ C.neg i) := by
  obtain ⟨h₁,h₂,h₃⟩ := A.slide φ i
  rcases C.moves with ⟨hp,hn⟩|⟨hp,hn⟩|⟨hp,hn⟩ <;> rw [hp,hn]
  · exact h₁
  · exact h₂
  exact h₃

def Window (x y : Word) := At 7 15 x y ∨ At 15 23 x y ∨ At 7 23 x y

theorem Slice.fixed (C : Slice addresses f φ S) :
    let X := reading addresses φ C.pos
    let Y := reading addresses φ C.neg
    (∀ i, At 7 15 (X i) (Y i)) ∨ (∀ i, At 15 23 (X i) (Y i)) ∨
      (∀ i, At 7 23 (X i) (Y i)) := by
  dsimp only
  rcases C.moves with ⟨hp,hn⟩|⟨hp,hn⟩|⟨hp,hn⟩ <;> rw [hp,hn]
  · exact .inl fun i => (Front.located φ i).1
  · exact .inr (.inl fun i => (Front.located φ i).2.1)
  exact .inr (.inr fun i => (Front.located φ i).2.2)

theorem Slice.window (C : Slice addresses f φ S) (i : ℕ) :
    Window (reading addresses φ C.pos i) (reading addresses φ C.neg i) := by
  rcases C.fixed with h|h|h
  · exact .inl (h i)
  · exact .inr (.inl (h i))
  exact .inr (.inr (h i))

def Match (f : Word → Bool) (x y : Word) :=
  x ∈ sat.language ∧ y ∉ sat.language ∧ f x = f y

theorem obstruction {R : Word → Word → Prop}
    (h : ∀ f, ComputableInPolyTime f encBits encBool →
      ∃ x y, R x y ∧ Match f x y) : P encBits ≠ NP encBits := by
  intro he
  have hp : sat.language ∈ P encBits := by rw [he]; exact sat.in_NP
  obtain ⟨f,hf,hf'⟩ := mem_P.mp hp
  obtain ⟨x,y,_,hx,hy,hxy⟩ := h f hf
  exact hy ((hf' y).mpr (hxy ▸ (hf' x).mp hx))

theorem three_sites : P encBits ≠ NP encBits ↔
    ∀ f, ComputableInPolyTime f encBits encBool →
      ∃ x y, Window x y ∧ Match f x y := by
  refine ⟨?_,obstruction⟩
  intro h f hf
  obtain ⟨φ,_,_,S,hs,⟨C⟩⟩ := abundant addresses h hf 0 0 0
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  exact ⟨_,_,C.window i,C.truth i,C.falsehood i,(C.on i hi).trans (C.off i hi).symm⟩
end QGCT.Triples
