module

public import QGCT.Comparison.Gate
import Mathlib.Data.Set.Finite.List

/-!
# Two complexity classes from a single length switch
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform QGCT.Uniform.Level
open scoped Classical

namespace QGCT.Comparison

open QGCT.Uniform.Search

def Easy (s : Bool) (A : Set Word) := if s then Advice A else A ∈ P encBits

variable {s : Bool} {A : Set Word}

theorem Easy.agree (h : Easy s A) :
    ∃ k : ℕ, ∀ x y, Compatible s k x y → (x ∈ A ↔ y ∈ A) := by
  cases s
  · obtain ⟨i,_,hi⟩ := exists_requirement_eq (show A ∈ P encBits from h) 0
    exact ⟨i+1,fun _ _ hc => by rw [← hi]; exact hc.2.2.2 _ (Nat.lt_succ_self _)⟩
  obtain ⟨S,hf,hp,ha⟩ := (show Advice A from h)
  obtain ⟨k,hk⟩ := Isolation.bounded_indices hf hp
  refine ⟨k,fun x y hc => ?_⟩
  obtain ⟨L,hL,hl⟩ := ha y.length
  obtain ⟨i,hi,rfl⟩ := hk L hL
  exact (hl _ (hc.1 rfl)).trans ((hc.2.2.2 _ hi).trans (hl _ rfl).symm)

theorem menu_split (h : ¬Advice A) (k : ℕ) :
    ∃ x ∈ A, ∃ y ∉ A, Compatible true k x y := by
  have hi (i : ℕ) : ∃ j, base j = requirement i := exhaustive (requirement_mem_P _)
  choose d hd using hi
  obtain ⟨m,hm⟩ := ((Set.finite_Iio k).image d).bddAbove
  obtain ⟨n,⟨⟨x,y⟩,⟨hx,hy,_,he⟩,ha,hb⟩,hn⟩ :=
    ((recurrent disjoint_compl_right (mt advice_iff.mpr h) (m+1)).and_eventually
      (eventually_ge_atTop k)).exists
  change x.length = n+1 at hx
  change y.length = n+1 at hy
  refine ⟨x,ha,y,hb,fun _ => hx.trans hy.symm,by omega,by omega,fun i hi => ?_⟩
  rw [← hd i]
  exact he (d i) (Nat.lt_succ_of_le (hm ⟨i,hi,rfl⟩))

theorem split (h : ¬Easy s A) (k : ℕ) :
    ∃ x ∈ A, ∃ y ∉ A, Compatible s k x y := by
  cases s
  · obtain ⟨x,y,hx,hy,ha,hb,he⟩ := split_atom requirement requirement_mem_P k
      (show A ∉ P encBits from h) (List.finite_length_le Bool k)
    exact ⟨x,ha,y,hb,fun ha => by contradiction,(lt_of_not_ge hx).le,(lt_of_not_ge hy).le,he⟩
  exact menu_split h k

theorem easy_iff :
    Easy s A ↔ ∃ k : ℕ, ∀ x y, Compatible s k x y → (x ∈ A ↔ y ∈ A) := by
  refine ⟨Easy.agree,?_⟩
  rintro ⟨k,hk⟩
  by_contra hn
  obtain ⟨x,hx,y,hy,hc⟩ := split hn k
  exact hy ((hk x y hc).mp hx)

end QGCT.Comparison
