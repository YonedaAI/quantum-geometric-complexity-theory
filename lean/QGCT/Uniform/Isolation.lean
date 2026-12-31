module

public import QGCT.Uniform.Unobservable
public import CslibFrontier.Computability.Complexity.Classes.Immune.RecursiveCore

import Mathlib.Data.Set.Finite.List

/-!
# Selecting the least isolated word

The score of a word is the number of initial polynomial-time
requirements that fail to isolate it in its full length sector,
capped by its length. Select one word of maximal score in each
nonempty slice of B. Constant advice for this single selector
forces a uniform bound on the isolation indices of every word of B.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open scoped Classical

namespace QGCT.Uniform.Level

def Isolates (L : Set Word) (x : Word) :=
  x ∈ L ∧ ∀ y ∈ L, y.length = x.length → x = y

def Covered (B : Set Word) :=
  ∃ k : ℕ, ∀ x ∈ B, ∃ i < k, Isolates (requirement i) x

namespace Isolation

def free (x : Word) (k : ℕ) := ∀ i < k, ¬Isolates (requirement i) x

variable {B : Set Word} {n k i j : ℕ} {x y : Word}

theorem down (h : free x k) (hi : i ≤ k) : free x i :=
  fun _ hj => h _ (lt_of_lt_of_le hj hi)

/-- Ties are resolved by length-lexicographic order. -/
def Good (B : Set Word) (n k i : ℕ) :=
  (word i).length = n ∧ word i ∈ B ∧ free (word i) k

def Chosen (B : Set Word) (n i : ℕ) :=
  ∃ k ≤ n, Good B n k i ∧
    (∀ j, Good B n k j → i ≤ j) ∧
    (k = n ∨ ∀ j, ¬Good B n (k+1) j)

def selector (B : Set Word) := {x | Chosen B x.length (index x)}

theorem max_score (hi : i ≤ n)
    (h : k = n ∨ ∀ j, ¬Good B n (k+1) j) (hg : Good B n i j) : i ≤ k := by
  rcases h with rfl | h
  · exact hi
  by_contra! hlt
  exact h j ⟨hg.1,hg.2.1,down hg.2.2 hlt⟩

theorem unique (hx : Chosen B n i) (hy : Chosen B n j) : i = j := by
  obtain ⟨k,hk,hg,hm,hu⟩ := hx
  obtain ⟨l,hl,hf,hn,hv⟩ := hy
  have he := le_antisymm (max_score hk hv hg) (max_score hl hu hf)
  subst l
  exact le_antisymm (hm j hf) (hn i hg)

theorem select (hx : x ∈ B) :
    ∃ y ∈ selector B, y.length = x.length ∧
      ∀ k ≤ x.length, free x k → free y k := by
  let n := x.length
  let P := fun k => ∃ i, Good B n k i
  have h : P 0 := ⟨index x,by
    rw [Good,word_index]
    exact ⟨rfl,hx,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩⟩
  let k := Nat.findGreatest P n
  have hk : P k := Nat.findGreatest_spec (Nat.zero_le _) h
  let j := Nat.find hk
  have hj : Good B n k j := Nat.find_spec hk
  have ha : Chosen B n j := by
    refine ⟨k,Nat.findGreatest_le _,hj,fun i hi => Nat.find_min' hk hi,?_⟩
    rcases (Nat.findGreatest_le (P := P) n).eq_or_lt with he|he
    · exact Or.inl he
    exact Or.inr fun i hi =>
      (Nat.not_succ_le_self k) (Nat.le_findGreatest he (show P (k+1) from ⟨i,hi⟩))
  refine ⟨word j,?_,hj.1,?_⟩
  · simpa only [selector,Set.mem_ofPred_eq,hj.1,index_word] using ha
  intro l hl hxl
  apply down hj.2.2
  exact Nat.le_findGreatest hl (show P l from ⟨index x,by
    rw [Good,word_index]
    exact ⟨rfl,hx,hxl⟩⟩)

theorem subset (B : Set Word) : selector B ⊆ B := by
  rintro x ⟨k,_,h,_⟩
  simpa only [word_index] using h.2.1

theorem singleton (hx : x ∈ selector B) (hy : y ∈ selector B)
    (he : y.length = x.length) : x = y := by
  have h : Chosen B x.length (index y) := he ▸ (show Chosen B y.length (index y) from hy)
  simpa only [word_index] using congrArg word (unique hx h)

theorem bounded_indices {S : Set (Set Word)} (hf : S.Finite) (hp : S ⊆ P encBits) :
    ∃ k : ℕ, ∀ L ∈ S, ∃ i < k, requirement i = L := by
  let f (L : Set Word) := if h : L ∈ S then (exists_requirement_eq (hp h) 0).choose else 0
  obtain ⟨m,hm⟩ := (hf.image f).bddAbove
  refine ⟨m+1,fun L hl => ⟨f L,Nat.lt_succ_of_le (hm ⟨L,hl,rfl⟩),?_⟩⟩
  simpa only [f,dite_eq_left hl] using (exists_requirement_eq (hp hl) 0).choose_spec.2

theorem covered (h : Advice (selector B)) : Covered B := by
  obtain ⟨S,hS,hp,hs⟩ := h
  obtain ⟨k,hk⟩ := bounded_indices hS hp
  have ht := (List.finite_length_le Bool k).image (fun x => ({x} : Set Word))
  obtain ⟨t,ht'⟩ := bounded_indices ht (by
    rintro L ⟨x,_,rfl⟩
    exact (Set.finite_singleton _).mem_P)
  refine ⟨max k t,fun x hx => ?_⟩
  by_cases hl : x.length ≤ k
  · obtain ⟨i,hi,he⟩ := ht' {x} ⟨x,hl,rfl⟩
    refine ⟨i,lt_of_lt_of_le hi (le_max_right _ _),?_⟩
    rw [he]
    exact ⟨rfl,fun y hy _ => (show y = x from hy).symm⟩
  obtain ⟨y,hy,he,hf⟩ := select hx
  obtain ⟨L,hL,ha⟩ := hs x.length
  obtain ⟨i,hi,hidx⟩ := hk L hL
  have hiso : Isolates (requirement i) y := by
    rw [hidx]
    exact ⟨(ha _ he).mp hy,fun z hz hz' => singleton hy ((ha _ (hz'.trans he)).mpr hz) hz'⟩
  by_contra! hn
  exact hf k (by omega) (fun j hj => hn j (lt_of_lt_of_le hj (le_max_left _ _))) i hi hiso

end Isolation
end QGCT.Uniform.Level
