module

public import QGCT.Quantum.EscapeRatio
public import QGCT.Quantum.PinCutConcentration

/-!
# Gates with no gate parents

Each gate with a lone mark and another omitted raw label forces a second raw-only gate. The second gates are distinct and cannot be incoming wires.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.PinCut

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

def dry (A : Finset (Gain C (arcInputs m))) :=
  (available A).filter fun g => ∀ r, ¬ Feeds C r g

def paid (A : Finset (Gain C (arcInputs m))) :=
  (dry A).filter fun g => Wire.gate g ∈ incoming A

include f hm hc

lemma companion (hg : g ∈ crowded A) :
    ∃ r ∈ dry A \ paid A, ∃ i, Lone A i g ∧ Reads C i r := by
  obtain ⟨i,j,a,hj,ne,ej⟩ := Pivotal.mem_crowded.mp hg
  obtain ⟨r,er,ei⟩ := a.another hm hc f.toFrame ne ej
  have ar := a.arm ei er f.toFrame
  have ej' : Reads C j r := by
    by_contra hn
    have only (l) (el : Reads C l r) : i = l := by
      by_contra he
      exact hn ((ar.same_partner hc (hamiltonian_resilient (by omega)) he ne el a.entry.2
        ej er) ▸ el)
    apply a.2.1
    refine mem_refund.mpr ⟨a.1,r,ar,?_,Or.inr only⟩
    intro hh
    obtain ⟨l,hl',el⟩ := mem_first.mp hh
    exact (info a.1).2.1 ((only _ el).symm ▸ hl')
  have only (l) (el : Reads C l r) : l = i ∨ l = j :=
    (other ei ej' (fun h => ne (Wire.input.inj h)) el).imp Wire.input.inj Wire.input.inj
  have hn : Wire.gate r ∉ incoming A := by
    intro h
    have hh : Wire.gate r ∈ incidences A (.input i) := mem_filter.mpr ⟨h,ei⟩
    rw [a.2.2,mem_singleton] at hh
    exact er (Wire.gate.inj hh)
  have hw : r ∉ reserved A := by
    intro h
    rcases mem_union.mp h with hd|hb
    · obtain ⟨l,hl,el⟩ := mem_first.mp hd
      rcases only _ el with rfl|rfl
      · exact (info a.1).2.1 hl
      exact (info hj).2.1 hl
    obtain ⟨l,hl,al⟩ := mem_bonus.mp hb
    rcases only _ al.1.reads with h|h
    · subst l
      exact a.2.1 (mem_refund.mpr ⟨hl,r,al⟩)
    subst l
    exact Arm.different f ar al.1 ne a.entry.2 ej er
  have ha : r ∈ available A := by
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_compl.mpr hw,(ar.open1 ei).outside⟩,?_⟩
    intro h
    obtain ⟨_,_,b,_⟩ := Pivotal.mem_crowded.mp h
    exact hn b.entry.1
  refine ⟨r,mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha,?_⟩,fun h => hn (mem_filter.mp h).2⟩,i,a,ei⟩
  intro t e
  rcases other ei ej' (fun h => ne (Wire.input.inj h)) e with h|h <;> contradiction

lemma companion_unique (hg : g ∈ crowded A) (a : Lone A i g) (b : Lone A j h)
    (ei : Reads C i r) (ej : Reads C j r) (ne : r ≠ g) : g = h := by
  obtain ⟨l,u,al,_,d,eu⟩ := Pivotal.mem_crowded.mp hg
  obtain rfl := al.unique hm hc f a
  by_cases he : l = j
  · subst j
    exact Wire.gate.inj (singleton_inj.mp (a.2.2.symm.trans b.2.2))
  have eq := (a.arm ei ne f.toFrame).same_partner hc (hamiltonian_resilient (by omega))
    he d ej a.entry.2 eu ne
  subst j
  have hh : Wire.gate g ∈ incidences A (.input u) := mem_filter.mpr ⟨a.entry.1,eu⟩
  rw [b.2.2,mem_singleton] at hh
  exact Wire.gate.inj hh

lemma dry_count : (crowded A).card+(paid A).card ≤ (dry A).card := by
  suffices h : (crowded A).card ≤ (dry A \ paid A).card by
    exact (Nat.add_le_add_right h _).trans_eq (card_sdiff_add_card_eq_card (filter_subset _ _))
  by_cases hn : (crowded A).Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hn]
  let : Nonempty (Fin C.size) := ⟨hn.choose⟩
  choose! v hv he using fun g hg => companion (g:=g) f hm hc hg
  apply card_le_card_of_injOn v hv
  intro g hg h hh e
  obtain ⟨i,a,ei⟩ := he g hg
  obtain ⟨j,b,ej⟩ := he h hh
  refine companion_unique f hm hc hg a b ei (e.symm ▸ ej) ?_
  intro eq
  have hr := (mem_sdiff.mp (hv g hg)).1
  exact (mem_sdiff.mp (mem_filter.mp hr).1).2 (eq.symm ▸ hg)

end QGCT.Quantum.PinCut
