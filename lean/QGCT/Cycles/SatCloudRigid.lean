module

public import QGCT.Cycles.SatCloudExact

/-!
# An eight-coordinate conjunction inside nine raw positions

Fix the two smallest variables to true. A four-bit outer payload can
satisfy its clause only if it decodes the positive literal on zero.
Every earlier end of that frame is contradictory. The final delimiter
is the sole frozen coordinate in a nine-bit block.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


open QGCT.Deletion (formula parse clause lit semantics)

theorem frame_head (u : Bool) (x : Word) :
    frames (u :: x) = undelimit (u :: x) :: frames (dropDelimited (u :: x)) :=
  frames_of_ne_nil (by simp)

theorem short_literal (w : Word) (hw : w.length ≤ 4) :
    w = [true,false,true,true] ∨
      ∀ l ∈ clause w, l = (0,false) ∨ l = (1,false) := by
  match w with
  | [] => simp [clause,frames_nil]
  | [a] =>
    cases a <;>
      simp [clause,frame_head] <;>
      decide
  | [a,b] =>
    cases a <;> cases b <;>
      simp [clause,frame_head] <;>
      decide
  | [a,b,c] =>
    cases a <;> cases b <;> cases c <;>
      simp [clause,frame_head] <;>
      decide
  | [a,b,c,d] =>
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [clause,frame_head] <;>
      decide
  | _::_::_::_::_::_ => simp only [List.length_cons] at hw;omega

theorem short_clause (τ : ℕ → Bool) (h₀ : τ 0 = true) (h₁ : τ 1 = true)
    (w : Word) (hw : w.length ≤ 4) (he : Clause.eval τ (clause w) = true) :
    w = [true,false,true,true] := by
  rcases short_literal w hw with h|h
  · exact h
  obtain ⟨l,hl,hv⟩ := List.any_eq_true.mp he
  rcases h _ hl with h|h <;> rw [h] at hv <;> simp [Literal.eval,h₀,h₁] at hv

def aim : BitString 8 := ![true,true,true,false,true,true,true,true]

def tile (v : BitString 8) :=
  [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,false]

theorem tile_size (v : BitString 8) (x : Word) :
    (undelimit (tile v ++ x)).length ≤ 4 := by
  cases h₁ : v 0 <;> cases h₂ : v 2 <;> cases h₃ : v 4 <;> cases h₄ : v 6 <;>
    simp [tile,h₁,h₂,h₃,h₄]

theorem tile_eq (v : BitString 8) (x : Word)
    (h : undelimit (tile v ++ x) = [true,false,true,true]) : v = aim := by
  cases h₁ : v 0 <;> cases h₂ : v 2 <;> cases h₃ : v 4 <;> cases h₄ : v 6 <;>
    simp [tile,h₁,h₂,h₃,h₄] at h
  obtain ⟨he,hf,hg,hh⟩ := h
  funext i
  fin_cases i <;> simp [aim,h₁,h₂,h₃,h₄,he,hf,hg,hh]

theorem tile_read (x : Word) :
    formula (tile aim ++ x) = [(0,true)] :: formula x := by
  rw [parse,parse,frames_of_ne_nil (by simp [tile]),List.map_cons]
  have h : undelimit (tile aim ++ x) = [true,false,true,true] := rfl
  have hh : dropDelimited (tile aim ++ x) = x := rfl
  rw [h,hh,clause]
  simp only [frame_head,undelimit_true_cons_cons,undelimit_nil,dropDelimited_true_cons_cons,
    dropDelimited_nil,frames_nil,List.map_cons,List.map_nil]
  rfl

theorem tile_check (v : BitString 8) (x : Word) (τ : ℕ → Bool)
    (h₀ : τ 0 = true) (h₁ : τ 1 = true) :
    CNF.eval τ (formula (tile v ++ x)) = true ↔
      v = aim ∧ CNF.eval τ (formula x) = true := by
  have hr : CNF.eval τ (formula (tile aim ++ x)) = true ↔ CNF.eval τ (formula x) = true := by
    rw [tile_read]
    simp [Clause.eval,Literal.eval,h₀]
  constructor
  · intro h
    have hv : v = aim := by
      apply tile_eq v x
      apply short_clause τ h₀ h₁ _ (tile_size v x)
      rw [CNF.eval_eq_true_iff] at h
      apply h
      rw [parse,frames_of_ne_nil (by simp [tile]),List.map_cons]
      exact List.mem_cons_self
    exact ⟨hv,hr.mp (hv ▸ h)⟩
  rintro ⟨rfl,h⟩
  exact hr.mpr h

end CloudGeometry

end QGCT.Cycles
