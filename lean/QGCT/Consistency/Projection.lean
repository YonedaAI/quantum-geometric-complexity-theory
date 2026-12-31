module

public import QGCT.Consistency.Restriction
public import CslibFrontier.Computability.Circuit.Boolean.Substitution

/-!
# Only three extra Boolean gates to recover the full SAT slice

The restriction fixes a prefix of the preprocessing circuit's
original input. Two shared constants and one possible output
negation suffice, irrespective of the size of the query apparatus.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split QGCT.Consistency.Frame

namespace Locks

variable {r h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {f : Word → Bool} {u v : BitString r} {i l : Name d}

namespace Master

variable {t : ℕ} {e : Bool}

open Cslib.Circuits Cslib.Circuits.Boolean Filter

def language (f : Word → Bool) : Language Bool := {w | f w = true}

def wire (z : Word) (m : ℕ) : Fin (z.length+m) → Fin m ⊕ Bool :=
  Fin.append (Sum.inr ∘ z.get) Sum.inl

theorem wiring (z : Word) (x : BitString m) :
    List.ofFn (substitute (wire z m) x) = z ++ List.ofFn x := by
  rw [List.ofFn_add]
  simp [wire,substitute]

theorem slice_value (f : Word → Bool) (z : Word) (x : BitString m) :
    (language f).slice (z.length+m) (substitute (wire z m) x) = f (z ++ List.ofFn x) := by
  apply Bool.eq_iff_iff.mpr
  rw [Language.slice,decide_eq_true_eq,wiring]
  rfl

theorem section_cost {e : Bool} {z : Word}
    (h : ∀ x : Word, x.length = m → (x ∈ Prefix.sat.language ↔ f (z ++ x) ≠ e)) :
    Centered.excess Prefix.sat.language m ≤ Centered.excess (language f) (z.length+m) + 3 := by
  rw [Centered.excess_eq,Centered.excess_eq]
  let g := (language f).slice (z.length+m)
  have hu := complexity_substitute_le (wire z m) g
  cases e
  · have he : Prefix.sat.language.slice m = fun x => g (substitute (wire z m) x) := by
      funext x
      unfold g
      rw [slice_value]
      simp [Language.slice,h _ List.length_ofFn]
    rw [he]
    exact hu.trans (Nat.add_le_add_left (by decide : 2 ≤ 3) _)
  have he : Prefix.sat.language.slice m = fun x => !g (substitute (wire z m) x) := by
    funext x
    unfold g
    rw [slice_value]
    simp [Language.slice,h _ List.length_ofFn]
  rw [he]
  apply (complexity_not_le _).trans
  exact Nat.add_le_add_right hu 1

theorem gates (hm : 2 ≤ m) (hr : r ≤ 2^m) (ha : AssistedAt f (length m r) t)
    (ht : 72*t^2 < 2^r) :
    complexity interpretation (single (Prefix.sat.language.slice m)) ≤
      complexity interpretation (single ((language f).slice (length m r))) + 3 := by
  obtain ⟨u,e,h⟩ := restriction hm hr ha ht
  have hg := section_cost h
  rw [code_size u hr,Centered.excess_eq,Centered.excess_eq] at hg
  exact hg


end Master

end Locks

end QGCT.Consistency
