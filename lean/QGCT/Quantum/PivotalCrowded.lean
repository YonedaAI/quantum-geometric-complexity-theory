module

public import QGCT.Quantum.PivotalDuplicate

/-!
# Recovering slots occupied by two omitted raw inputs

A gate housing a scarce mark with another raw mark cannot itself be a
reserved reader. Its two occupied slots and the absence of any original
reader predecessor will all count.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Pivotal

open QGCT.BooleanSemantics QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Promised (omitted Tags)

variable {m k : ℕ} {C : Circuit signature (m*m) 1}
  {A : Finset (Gain C (arcInputs m))} {i j l u : Fin (m*m)}
  {g h r s d t : Fin C.size} {w : Wire (m*m) C.size}

variable (f : Rigid A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))

def SharedRaw (A : Finset (Gain C (arcInputs m))) (g : Fin C.size) : Prop :=
  ∃ i j, Lone A i g ∧ j ∈ omitted A ∧ i ≠ j ∧ Reads C j g

open Classical in
def crowded (A : Finset (Gain C (arcInputs m))) :=
  univ.filter (SharedRaw A)

@[simp] lemma mem_crowded : g ∈ crowded A ↔ SharedRaw A g := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ _))

lemma no_gate (hg : g ∈ crowded A) : ¬ Feeds C d g := by
  obtain ⟨i,j,a,_,ne,ej⟩ := mem_crowded.mp hg
  intro he
  rcases other a.entry.2 ej (fun h => ne (Wire.input.inj h)) he with h|h <;> contradiction

include f hm hc in
lemma crowded_room : crowded A ⊆ Reclaim.room A := by
  intro g hg
  obtain ⟨i,j,a,hj,ne,ej⟩ := mem_crowded.mp hg
  refine mem_sdiff.mpr ⟨mem_compl.mpr ?_,(a.safe.gate a.entry.2).outside⟩
  have only (l) (el : Reads C l g) : l = i ∨ l = j :=
    (other a.entry.2 ej (fun h => ne (Wire.input.inj h)) el).imp Wire.input.inj Wire.input.inj
  intro h
  rcases mem_union.mp h with hd|hb
  · obtain ⟨l,hl,el⟩ := mem_first.mp hd
    rcases only _ el with rfl|rfl
    · exact (info a.1).2.1 hl
    exact (info hj).2.1 hl
  obtain ⟨l,hl,al⟩ := mem_bonus.mp hb
  rcases only _ al.1.reads with h|h
  · subst l
    exact a.2.1 (mem_refund.mpr ⟨hl,g,al⟩)
  subst l
  have bj := al.2.2.resolve_right (fun h => ne (h _ a.entry.2).symm)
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
  exact Arm.different f ar (Arm.of_stem f.toFrame bj ej') ne a.entry.2 ej er

end QGCT.Quantum.Pivotal
