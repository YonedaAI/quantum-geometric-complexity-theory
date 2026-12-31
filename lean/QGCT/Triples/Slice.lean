module

public import QGCT.Triples.Poll
public import QGCT.Triples.Parity

/-!
# Uniform control signs on a large family of tags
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

variable {φ : Formula} {a q : ℕ}

theorem half {S : Finset ℕ} (hs : 2*q < S.card) (g : ℕ → Bool) :
    ∃ b, ∃ T ⊆ S, q < T.card ∧ ∀ i ∈ T, g i = b := by
  have hc := card_filter_add_card_filter_not (s:=S) (fun i => g i = true)
  simp only [Bool.not_eq_true] at hc
  by_cases h : q < (S.filter fun i => g i = true).card
  · exact ⟨true,_,filter_subset _ _,h,fun _ t => (mem_filter.mp t).2⟩
  exact ⟨false,S.filter fun i => g i = false,filter_subset _ _,by omega,
    fun _ t => (mem_filter.mp t).2⟩

def Rises (p q : Bool × Bool) :=
  (p = (true,false) ∧ q = (false,false)) ∨
  (p = (true,true) ∧ q = (true,false)) ∨
  (p = (true,true) ∧ q = (false,false))

variable (A : Test)

def reading (φ : Formula) (c : Bool × Bool) (i : ℕ) := A.word φ i c.1 c.2

structure Slice (f : Word → Bool) (φ : Formula) (S : Finset ℕ) where
  pos : Bool × Bool
  neg : Bool × Bool
  color : Bool
  truth : ∀ i, reading A φ pos i ∈ sat.language
  falsehood : ∀ i, reading A φ neg i ∉ sat.language
  moves : Rises pos neg
  on : ∀ i ∈ S, f (reading A φ pos i) = color
  off : ∀ i ∈ S, f (reading A φ neg i) = color
  bounds : ∀ i ∈ S, i < 2^size φ

theorem err_tags (he : ¬(vote A f a d φ = true ↔ φ.Satisfiable)) :
    let q := quota a d (size φ)
    ∃ S : Finset ℕ, q < S.card ∧ ∀ j ∈ S,
      j < 2*q+1 ∧ (f (A.word φ j true false) = f (A.word φ j false false) ↔ φ.Satisfiable) := by
  let q := quota a d (size φ)
  have hp := vote_iff A f a d φ
  by_cases h : φ.Satisfiable
  · have hl : (Relay.population q (differs A f φ) true).card ≤ q :=
      le_of_not_gt (fun ht => he (iff_of_true (hp.mpr ht) h))
    have ht := Relay.total q (differs A f φ)
    refine ⟨Relay.population q (differs A f φ) false,by omega,fun j hj => ?_⟩
    obtain ⟨hj,hh⟩ := mem_filter.mp hj
    exact ⟨mem_range.mp hj,iff_of_true (by simpa [differs] using hh) h⟩
  refine ⟨_,hp.mp (by by_contra hn; exact he (iff_of_false hn h)),fun j hj => ?_⟩
  obtain ⟨hj,hh⟩ := mem_filter.mp hj
  exact ⟨mem_range.mp hj,iff_of_false (by simpa [differs] using hh) h⟩
end QGCT.Triples
