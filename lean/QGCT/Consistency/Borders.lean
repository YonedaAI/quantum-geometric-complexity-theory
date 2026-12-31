module

public import QGCT.Consistency.Contrast

/-!
# Neutral intervals with only three boundary conditions

A marked coordinate in a neutral interval of length at least
eight may be given either value except at the first, last, and
third-from-last positions. The short basis words below certify
these exact boundary conditions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.LocalBits

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning QGCT.Consistency.Fragment Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}


structure Pattern where
  sites : Finset ℕ
  want : ℕ → Bool
  apart : ∀ i ∈ sites, ∀ j ∈ sites, i < j → i+11 < j

variable {R : Pattern}

def AgreesAt (R : Pattern) (p : ℕ) (x : Word) :=
  ∀ i, i < x.length → p+i ∈ R.sites → x[i]? = some (R.want (p+i))

def Begins (R : Pattern) (p : ℕ) := p ∈ R.sites → R.want p = true

def Ends (R : Pattern) (q : ℕ) :=
  ∀ i ∈ R.sites, (i+1 = q → R.want i = false) ∧ (i+3 = q → R.want i = true)

theorem AgreesAt.append (h : AgreesAt R p x) (g : AgreesAt R q y) (he : p+x.length = q) :
    AgreesAt R p (x ++ y) := by
  intro i hi hm
  rw [List.length_append] at hi
  by_cases hh : i < x.length
  · rw [List.getElem?_append_left hh]
    exact h i hh hm
  rw [List.getElem?_append_right (by omega : x.length ≤ i)]
  have hq : p+i = q+(i-x.length) := by omega
  rw [hq] at hm ⊢
  exact g _ (by omega) hm

def Legal (n i : ℕ) (b : Bool) :=
  (i = 0 → b = true) ∧ (i+1 = n → b = false) ∧ (i+3 = n → b = true)

instance : Decidable (Legal n i b) := by unfold Legal; infer_instance

def basisWords := ["10010100","11100110","10011100","100100100","101011110",
  "110100100","1001010100","1110100110","1001011100"]

theorem small (hn : 8 ≤ n) (hn' : n ≤ 10) (hi : i < n) (hb : Legal n i b) :
    ∃ x : Word, x.length = n ∧ x[i]? = some b ∧ Clean x true := by
  have hv : basisWords.all (fun s =>
      decide (Certified (letters s) ∧ check (letters s) = true)) = true := by decide
  have hh : ∀ n : Fin 11, 8 ≤ n.val → ∀ i : Fin 10, i.val < n.val →
      ∀ b : Bool, Legal n i b → basisWords.any (fun s =>
        decide ((letters s).length = n.val ∧ (letters s)[i.val]? = some b)) = true := by decide
  obtain ⟨s,hs,hs'⟩ := List.any_eq_true.mp (hh ⟨n,by omega⟩ hn ⟨i,by omega⟩ hi b hb)
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true (List.all_eq_true.mp hv s hs)
  obtain ⟨h₃,h₄⟩ := of_decide_eq_true hs'
  exact ⟨_,h₃,h₄,clean (h₂ ▸ h₁.value)⟩

theorem early (hi : i ≤ 3) (hb : i = 0 → b = true) :
    ∃ x : Word, x.length ≤ i+3 ∧ x[i]? = some b ∧ Clean x true := by
  have h : ∀ i : Fin 4, ∀ b : Bool, (i.val = 0 → b = true) →
      ["100","110","10100","11110"].any (fun s =>
        decide ((letters s).length ≤ i.val+3 ∧ (letters s)[i.val]? = some b ∧
          Certified (letters s) ∧ check (letters s) = true)) = true := by decide
  obtain ⟨_,_,hs⟩ := List.any_eq_true.mp (h ⟨i,by omega⟩ b hb)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := of_decide_eq_true hs
  exact ⟨_,h₁,h₂,clean (h₄ ▸ h₃.value)⟩

end QGCT.Consistency.LocalBits
