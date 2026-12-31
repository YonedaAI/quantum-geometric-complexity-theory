module

public import QGCT.Consistency.Tickets

/-!
# Separated constraints in raw word coordinates

The margin conditions leave room to prescribe any bit in a
three-bit negative unit. The surrounding pads can take every
length at least five.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Fragment

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix QGCT.Deletion QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}


structure Marks where
  sites : Finset ℕ
  want : ℕ → Bool
  apart : ∀ i ∈ sites, ∀ j ∈ sites, i < j → i+55 < j

variable {R : Marks}

def Matches (R : Marks) (p : ℕ) (x : Word) :=
  ∀ i, i < x.length → p+i ∈ R.sites → x[i]? = some (R.want (p+i))

def Starts (R : Marks) (p : ℕ) := ∀ i ∈ R.sites, p ≤ i → p+6 ≤ i

def Stops (R : Marks) (p : ℕ) := ∀ i ∈ R.sites, i < p → i+7 ≤ p

theorem Matches.append (h : Matches R p x) (g : Matches R q y) (he : p+x.length = q) :
    Matches R p (x ++ y) := by
  intro i hi hm
  rw [List.length_append] at hi
  by_cases hh : i < x.length
  · rw [List.getElem?_append_left hh]
    exact h i hh hm
  rw [List.getElem?_append_right (by omega : x.length ≤ i)]
  have hq : p+i = q+(i-x.length) := by omega
  rw [hq] at hm ⊢
  exact g _ (by omega) hm

theorem one (a : Bool) : Value [true,a,false] true := by
  have he : [true,a,false] = delimit [a] := rfl
  rw [he]
  refine ⟨_,Closed.single _,fun τ ht => ?_⟩
  have hh : clause [a] = [(0,false)] := by
    cases a <;> simp only [clause,First.frames_cons,dropDelimited,frames_nil,
      List.map_cons,List.map_nil] <;> rfl
  have h : τ 0 = false := ht 0 (by decide)
  simp [hh,Clause.eval,Literal.eval,h]

theorem five : Value [true,false,true,false,false] true := by
  have he : [true,false,true,false,false] = delimit [false,false] := rfl
  rw [he]
  refine ⟨_,Closed.single _,fun τ ht => ?_⟩
  have hh : clause [false,false] = [(0,false),(0,false)] := by
    simp only [clause,First.frames_cons,dropDelimited,frames_nil,List.map_cons,List.map_nil]
    rfl
  have h : τ 0 = false := ht 0 (by decide)
  simp [hh,Clause.eval,Literal.eval,h]

theorem seven : Value [true,false,true,false,true,false,false] true := by
  have he : [true,false,true,false,true,false,false] = delimit [false,false,false] := rfl
  rw [he]
  refine ⟨_,Closed.single _,fun τ ht => ?_⟩
  have hh : clause [false,false,false] = [(0,false),(0,false),(0,false)] := by
    simp only [clause,First.frames_cons,dropDelimited,frames_nil,List.map_cons,List.map_nil]
    rfl
  have h : τ 0 = false := ht 0 (by decide)
  simp [hh,Clause.eval,Literal.eval,h]

theorem flexible (hn : 5 ≤ n) : ∃ x : Word, x.length = n ∧ Value x true := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 8
    · have : n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases this with rfl|rfl|rfl
      · exact ⟨_,rfl,five⟩
      · exact ⟨_,rfl,(one true).append (one true)⟩
      exact ⟨_,rfl,seven⟩
    obtain ⟨x,hx,hv⟩ := ih (n-3) (by omega) (by omega)
    exact ⟨_,by simp [hx]; omega,hv.pre (one true)⟩

end QGCT.Consistency.Fragment
