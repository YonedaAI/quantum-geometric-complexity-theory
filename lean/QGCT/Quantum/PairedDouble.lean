module

public import QGCT.Quantum.PairedInterception

/-!
# A second outward reading at a mixed occupied wire
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Paired

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)

open QGCT.Quantum.Promised (omitted Tags)
open QGCT.Quantum.Pivotal (crowded duplicate)

variable {w : Wire (m*m) C.size}
variable (f : Rigid A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))


open QGCT.Quantum.Escape

open QGCT.Quantum.PinCut

variable {d u y : Fin C.size} {l : Fin (m*m)}
variable (ht : 2*(k+1)^t+2 < m)

def escapes (A : Finset (Gain C (arcInputs m))) (k t : ℕ) (i : Fin (m*m)) :=
  univ.filter fun g => Eligible A i g ∧ ∃ h ∈ outer A k t, Feeds C g h

def strong (A : Finset (Gain C (arcInputs m))) (k t : ℕ) :=
  (premium A).filter fun i => i ∈ duplicate A ∧ 1 < (escapes A k t i).card

def waiver (A : Finset (Gain C (arcInputs m))) :=
  (incoming A \ externalWires A) ∪ (extra A).biUnion (args C)

lemma waiver_count (A : Finset (Gain C (arcInputs m))) :
    (waiver A).card ≤ (leftovers A).card+2+2*(extra A).card := by
  have hs : externalWires A ⊆ incoming A := subset_union_left.trans subset_union_left
  have he : (incoming A \ externalWires A).card ≤ (leftovers A).card+2 := by
    have := card_sdiff_add_card_eq_card hs
    have := incoming_count A
    omega
  exact (card_union_le _ _).trans (Nat.add_le_add he (card_biUnion_le.trans
    ((sum_le_sum (fun g _ => card_args C g)).trans_eq (by simp [mul_comm]))))

lemma lone_low (a : Lone A i g) (f : Frame A) : Low C i := by
  by_cases h : ∃ r, Reads C i r ∧ r ≠ g
  · obtain ⟨r,er,ne⟩ := h
    exact low (a.arm er ne f)
  exact ⟨g,g,fun r e => Or.inl (Classical.byContradiction fun n => h ⟨r,e,n⟩)⟩

include f

lemma leaves (hw : Wire.gate g ∈ incoming A) (hn : Wire.gate g ∉ waiver A) :
    g ∉ Escape.layer A k t := by
  have he : Wire.gate g ∈ externalWires A :=
    Classical.byContradiction fun he => hn (mem_union_left _ (mem_sdiff.mpr ⟨hw,he⟩))
  obtain ⟨p,hp,e⟩ := mem_biUnion.mp (mem_sdiff.mp he).1
  have hs : p ∈ spent A :=
    Classical.byContradiction fun hs => hn (mem_union_right _
      (mem_biUnion.mpr ⟨p,mem_sdiff.mpr ⟨hp,hs⟩,e⟩))
  have hr : p ∉ reserved A := fun h => (Reclaim.clear f h).outside hs
  intro hg
  exact (mem_sdiff.mp (mem_sdiff.mp (layer_sub (stays hg e hr))).1).2 hs

include hm hc ht

theorem second (a : Lone A i g) (hj : j ∈ omitted A)
    (hj' : Tags A j (.gate d)) (eg : Feeds C d g)
    (hn : Wire.gate g ∉ waiver A) : j ∈ strong A k t := by
  rcases hj' with ⟨_,he⟩|he
  swap
  · contradiction
  rw [Marks] at he
  obtain ⟨st,ed⟩ := he
  have hd := Pivotal.multiple f hm hc a hj st ed eg
  have hp : j ∈ premium A :=
    mem_premium.mpr ⟨Pivotal.duplicate_refund f hd,Or.inl st⟩
  have ok {p} (e : Reads C j p) : Eligible A j p :=
    ⟨Arm.of_stem f.toFrame st e,(Pivotal.mem_duplicate.mp hd).2.2 p e,Or.inl st⟩
  have d' := ok ed
  obtain ⟨r,ne,er⟩ := d'.1.another
  have r' := ok er
  obtain ⟨u,hu,eu⟩ := Pivotal.use_available f d (eligible_reserved hj d')
  have eq := d'.1.unique eg u eu
  subst u
  have hg : g ∈ outer A k t := mem_sdiff.mpr ⟨hu,leaves f a.entry.1 hn⟩
  have hr := other_escapes f hc ht r'.1 d'.1 (eligible_reserved hj r') ne.symm
    eg a.entry.2 (lone_low a f.toFrame)
  exact mem_filter.mpr ⟨hp,hd,one_lt_card.mpr ⟨d,
    mem_filter.mpr ⟨mem_univ _,d',g,hg,eg⟩,r,mem_filter.mpr ⟨mem_univ _,r',hr⟩,ne⟩⟩

end QGCT.Quantum.Paired
