module

public import QGCT.Quantum.TripodCharge
public import QGCT.Quantum.ReclaimExposure

/-!
# Preparing a maximal packing for additional local changes

Removing unpaid gates from the dead list does not change the labels or payments of a gain. With this convention the first compiler leaves every gate outside the covered set untouched.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Tripod

open QGCT.BooleanSemantics QGCT.Quantum.Frontier QGCT.Quantum.Localize

variable {n s : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {A : Finset (Gain C E)} {g h : Fin C.size} {w : Wire n C.size}
  {H B : Finset (Fin C.size)} {z x : BitString n} {T : Finset (Fin n)}

open scoped Classical

def Pruned (A : Finset (Gain C E)) := ∀ p ∈ A, p.dead ⊆ p.paid

theorem pruned_exists (C : Circuit signature n 1) (E : Finset (Fin n)) :
    ∃ A : Finset (Gain C E), MaxTied A ∧ (∀ p ∈ A, Tied p) ∧ Pruned A := by
  obtain ⟨A,hA,ht,hm⟩ := maximal_for C E (fun p => Tied p ∧ p.dead ⊆ p.paid)
  refine ⟨A,⟨hA,?_⟩,fun p h => (ht p h).1,fun p h => (ht p h).2⟩
  intro p h hd he
  let q : Gain C E := { p with
    dead := p.dead ∩ p.paid
    out := fun g hg => p.out g (mem_inter.mp hg).1
    sealed := fun g hg => p.sealed g (mem_inter.mp hg).1
    saved := fun g hg hn => p.saved g hg fun e => hn (mem_inter.mpr ⟨e,hg⟩) }
  have hc : Capped q :=
    (Nat.add_le_add_right (card_le_card inter_subset_left) _).trans h.1
  exact hm q ⟨⟨hc,h.2⟩,inter_subset_right⟩ hd he

variable (M : Assignment A)

lemma dead_off (ha : Pruned A) (hg : g ∉ covered A) : watch A (.gate g) = none := by
  cases e : watch A (.gate g) with
  | none => rfl
  | some p =>
    obtain ⟨hp,t,ht,he⟩ := watch_some e
    obtain rfl := Wire.gate.inj he
    exact False.elim (hg (spent_sub _ (mem_biUnion.mpr ⟨p,hp,ha p hp ht⟩)))

lemma user_off (hg : g ∉ covered A) (e : w ∈ args C g) : watch A w = none := by
  cases h : watch A w with
  | none => rfl
  | some p =>
    obtain ⟨hp,t,ht,rfl⟩ := watch_some h
    obtain ⟨c,hc⟩ := p.sealed _ ht _ e
    exact False.elim (hg (mem_union_right _ (mem_locked.mpr ⟨p,hp,c,hc⟩)))

lemma unmasked (ha : Pruned A) (hg : g ∉ covered A) : M.pulse M.z g = false := by
  have off (r) : watch A (M.child g r) = none := by
    rw [Assignment.child]
    split
    · exact user_off hg (mem_image_of_mem _ (mem_univ _))
    exact watch_input _ _
  simp [Assignment.pulse,dead_off ha hg,off,test]

lemma free_value (ha : Pruned A) (hg : g ∉ covered A) (x : BitString n) :
    traceAt M.circuit x (.gate (addr g 11)) = traceAt C x (.gate g) :=
  (M.value_lift x (.gate g)).trans (M.inactive_trace (unmasked M ha hg) x).1

end QGCT.Quantum.Tripod
