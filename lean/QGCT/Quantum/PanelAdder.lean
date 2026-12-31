module

public import QGCT.Quantum.ShieldRestriction
public import Cslib.Computability.Circuit.Boolean.Synthesis

/-!
# A shared Boolean full adder

The targets are monotone graph properties, while the implementing
circuits may use the whole De Morgan basis. In particular we can
count a list of bits with a linear number of shared gates.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

namespace QGCT.Quantum.Panel

variable {n : ℕ} {s : Set (BooleanFunction n)}
  {f g h : BooleanFunction n} {l : List (BooleanFunction n)}

def plus (f g : BooleanFunction n) : BooleanFunction n :=
  fun x => (f x || g x) && (!(f x && g x))

def carry (f g h : BooleanFunction n) : BooleanFunction n :=
  fun x => (f x && g x) || ((f x || g x) && h x)

def pool (l : List (BooleanFunction n)) := {f | f ∈ l}

def total : List (BooleanFunction n) → BitString n → ℕ
  | [], _ => 0
  | f::l, x => (f x).toNat + total l x

def value : List (BooleanFunction n) → BitString n → ℕ
  | [], _ => 0
  | f::l, x => (f x).toNat + 2*value l x

lemma plus_cost (hf : f ∈ s) (hg : g ∈ s) :
    Synthesis interpretation s {plus f g} 4 := by
  have a : Synthesis interpretation s {f} 0 := Synthesis.of_mem hf
  have b : Synthesis interpretation s {g} 0 := Synthesis.of_mem hg
  exact (a.or b).and (a.and b).not

lemma adder (hf : f ∈ s) (hg : g ∈ s) (hh : h ∈ s) :
    Synthesis interpretation s {plus (plus f g) h, carry f g h} 12 := by
  have a : Synthesis interpretation s {f} 0 := Synthesis.of_mem hf
  have b : Synthesis interpretation s {g} 0 := Synthesis.of_mem hg
  have c : Synthesis interpretation s {h} 0 := Synthesis.of_mem hh
  have hc : Synthesis interpretation s {carry f g h} 4 :=
    (a.and b).or ((a.or b).and c)
  have hsum : Synthesis interpretation s {plus (plus f g) h} 8 :=
    (plus_cost hf hg).trans (plus_cost (Or.inr rfl) (Or.inl hh))
  exact (hsum.union hc).mono Set.Subset.rfl (by intro x hx;exact hx) le_rfl

lemma add_two (x : BitString n) :
    (f x).toNat + (g x).toNat =
      (plus f g x).toNat + 2*(f x && g x).toNat := by
  unfold plus
  cases f x <;> cases g x <;> rfl

lemma add_three (x : BitString n) :
    (f x).toNat + (g x).toNat + (h x).toNat =
      (plus (plus f g) h x).toNat + 2*(carry f g h x).toNat := by
  unfold plus carry
  cases f x <;> cases g x <;> cases h x <;> rfl

@[simp] lemma pool_nil : pool (n:=n) [] = ∅ := by ext; simp [pool]

@[simp] lemma pool_cons (f : BooleanFunction n) (l) :
    pool (f::l) = insert f (pool l) := by ext; simp [pool]

lemma split (h : pool (f::l) ⊆ s) : f ∈ s ∧ pool l ⊆ s := by
  simpa only [pool_cons, Set.insert_subset_iff] using h

end QGCT.Quantum.Panel
