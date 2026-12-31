module

public import QGCT.Quantum.BeaconRatio

/-!
# Prescribing the reverse of a programmable arc
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Paired

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Scope
open QGCT.Quantum.Bridge Equiv.Perm

variable {m k : ℕ} {J : Type} {D X : Finset (Fin m)} {p a b u w v q d : Fin m}
    {R : Finset (Arc m)} {L S : Finset (Fin (m*m))}
    {read : J → BitString (m*m) → Bool}
    {key : Fin (m*m) → Fin (m*m)} {z : BitString (m*m)}
    {A : Device D X p R S read}

open scoped Classical

/-- Leaving w by a fresh vertex makes a spare reverse arc irrelevant.
The new vertex has w as its only possible predecessor. -/
def split (D : Finset (Fin m)) (G : Graph m) (u w q : Fin m) (c : Bool) : Graph m :=
  fun i j => if i = w then j = q ∨ (j = u ∧ c = true)
    else j ∈ D ∧ G (if i = q then w else i) j

theorem split_ok {G : Graph m} {c : Bool} (hw : w ∈ D) (hq : q ∉ D) :
    Spans (insert q D) (split D G u w q c) ↔ Spans D G := by
  rw [← inserted hw hq]
  constructor
  · rintro ⟨ρ,hρ,ht⟩
    have eq : ρ w = q := by
      have he : split D G u w q c (ρ.symm q) q := by
        simpa only [Equiv.apply_symm_apply] using ht (ρ.symm q)
          ((mem_cyclesOn.mp hρ).1.inv.1.mapsTo (mem_insert_self _ _))
      apply (ρ.symm_apply_eq.mp _).symm
      unfold split at he
      grind
    exact ⟨ρ,hρ,fun i hi => by have := ht i hi;unfold split at this;unfold graft;grind⟩
  exact fun h => h.mono fun i _ j _ he => by unfold split;unfold graft at he;grind

def reverse (A : Device D X p R S read) (hw : w ∈ D) (hn : w ∉ X) (he : w ≠ p)
    (hq : q ∉ D) (u : Fin m) (c : Bool)
    (hc : ∀ s t x y j, j ∈ D → (A.graph s x w j ↔ A.graph t y w j)) :
    Device (insert q D) X p R S read where
  graph s x := split D (A.graph s x) u w q c
  sub := A.sub.trans (subset_insert _ _)
  backup := mem_insert_of_mem A.backup
  clean := A.clean
  spans _ _ := (split_ok hw hq).trans (A.spans _ _)
  data s x i j hi hj := by
    simp only [split,ite_eq_right (ne_of_mem_of_not_mem hi hn),
      ite_eq_right (ne_of_mem_of_not_mem (A.sub hi) hq),and_iff_right (A.sub hj)]
    exact A.data _ _ _ _ hi hj
  constant s t x y j _ := by
    have := A.constant s t x y j
    have := ne_of_mem_of_not_mem A.backup hq
    unfold split
    grind
  input s x y i j hi hj h := by
    have := A.input s x y i j
    have := hc s s x y j
    simp only [mem_insert] at hi
    unfold split
    grind
  program s t x i j hi hj h hl := by
    have : i ∈ D → j ∈ D → (A.graph s x i j ↔ A.graph t x i j) :=
      fun ha hb => A.program s t x i j ha hb h hl
    have := hc s t x x j
    simp only [mem_insert] at hi
    unfold split
    grind

lemma reverse_bit (hw : w ∈ D) (hn : w ∉ X) (he : w ≠ p)
    (hq : q ∉ D) (hu : u ∈ D) (c : Bool)
    (hc : ∀ s t x y j, j ∈ D → (A.graph s x w j ↔ A.graph t y w j)) :
    ∀ s x, (reverse A hw hn he hq u c hc).graph s x w u ↔ c = true := by
  intro s x
  simp [reverse,split,ne_of_mem_of_not_mem hu hq]

end QGCT.Quantum.Paired
