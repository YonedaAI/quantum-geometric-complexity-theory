module

public import QGCT.Swap.Separation

/-!
# Errors force one of three geometrically localized comparisons
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Swap

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry
open QGCT.Consistency.Width (Regular Aligned Step Adjacent Breach)
open QGCT.Triples (Window At)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}
local notation "liftName" => QGCT.Triples.address

inductive Move where
  | lower | higher | across
  deriving DecidableEq, Fintype

def pos : Move → ℕ
  | .lower => 2
  | _ => 4

def neg : Move → ℕ
  | .higher => 2
  | _ => 1

theorem lanes (a : Move) : lane (pos a) ∧ lane (neg a) := by
  cases a <;> simp [lane,pos,neg]

theorem sites (a : Move) :
    (∀ v : BitString d, At 7 15 (word v (pos a)) (word v (neg a))) ∨
    (∀ v : BitString d, At 15 23 (word v (pos a)) (word v (neg a))) ∨
    (∀ v : BitString d, At 7 23 (word v (pos a)) (word v (neg a))) := by
  cases a
  · left
    intro v
    obtain ⟨s,hl,hm,_⟩ := group v
    simp only [pos,neg,hl,hm]
    exact Triples.Front.first.right s
  · right; left
    intro v
    obtain ⟨s,_,hm,hh⟩ := group v
    simp only [pos,neg,hm,hh]
    exact Triples.Front.second.right s
  right; right
  intro v
  obtain ⟨s,hl,_,hh⟩ := group v
  simp only [pos,neg,hl,hh]
  exact Triples.Front.both.right s

def Pair (f : Word → Bool) (v : BitString d) (a : Move) (b : Bool) :=
  word v (pos a) ∈ sat.language ∧ word v (neg a) ∉ sat.language ∧
  f (word v (pos a)) = b ∧ f (word v (neg a)) = b

theorem pair (hd : 0 < d) {v : BitString d} (he : v ∈ errors f d) :
    ∃ m : Move × Bool, Pair f v m.1 m.2 := by
  have hx := error_at he
  by_cases h : bitParity v = true
  · exact ⟨(.lower,f (word v 1)),(middle hd v).mpr h,low _,hx.mpr h,rfl⟩
  have hn := mt hx.mp h
  by_cases hh : f (word v 4) = f (word v 1)
  · exact ⟨(.across,f (word v 1)),high hd _,low _,hh,rfl⟩
  exact ⟨(.higher,f (word v 4)),high hd _,mt (middle hd v).mp h,rfl,
    (show ∀ a b c : Bool, a ≠ c → b ≠ c → a = b by decide) _ _ _ hn hh⟩
end QGCT.Swap
