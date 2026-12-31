module

public import QGCT.Quantum.ReclaimPartners
public import QGCT.Quantum.ReclaimExposure

/-!
# An additional reader for every omitted stem
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Reclaim

open QGCT.BooleanSemantics QGCT.Quantum.Frontier QGCT.Quantum.Ports
open QGCT.Quantum.Promised (omitted Tags)

variable {m k : ℕ} {C : Circuit signature (m*m) 1}
  {A : Finset (Gain C (arcInputs m))} {i j l : Fin (m*m)}
  {g h r s : Fin C.size} {w : Wire (m*m) C.size}

def Eligible (A : Finset (Gain C (arcInputs m))) (i : Fin (m*m)) (g : Fin C.size) :=
  Arm A i g ∧ g ∉ first C (selected A) ∧ (Stem A i ∨ ∀ j, Reads C j g → i = j)

open Classical in
def refund (A : Finset (Gain C (arcInputs m))) :=
  (omitted A).filter fun i => ∃ g, Eligible A i g

@[simp] lemma mem_refund : i ∈ refund A ↔ i ∈ omitted A ∧ ∃ g, Eligible A i g := by
  classical
  exact mem_filter

lemma info (hi : i ∈ omitted A) : i ∈ arcInputs m ∧ i ∉ selected A ∧ i ∉ used A := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp hi
  simp only [mem_union,not_or] at h'
  exact ⟨h,h'.1.1.1,h'.1.2⟩

lemma unique (hm : 30 ≤ m) (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hi : i ∈ omitted A) (hj : j ∈ omitted A) (ei : Eligible A i g) (ej : Eligible A j g) :
    i = j := by
  rcases ei.2.2 with us|u
  · rcases ej.2.2 with vs|v
    · exact no_second_loss hc (hamiltonian_resilient (by omega)) ei.1.toFrame us vs
        (info hi).2.1 (info hj).2.1 ei.1.reads ej.1.reads
    exact (v _ ei.1.reads).symm
  exact u _ ej.1.reads

lemma raw (hm : 30 ≤ m) (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (f : Rigid A) (hi : i ∈ omitted A) (he : Tags A i w) (hn : i ∉ refund A) :
    w = .input i := by
  rcases he with ⟨_,he⟩|he
  · cases w with
    | input t => exact congrArg _ (Eq.symm he)
    | gate g =>
      rw [Marks] at he
      obtain ⟨g,ag,hg⟩ := extra_stem hc (hamiltonian_resilient (by omega))
        f he.1 (info hi).2.1
      exact (hn (mem_refund.mpr ⟨hi,g,ag,hg,Or.inl he.1⟩)).elim
  exact he

def incidences (A : Finset (Gain C (arcInputs m))) (w : Wire (m*m) C.size) :=
  (incoming A).filter fun v => w ∈ parents C v

lemma occurs (hw : w ∈ layer A 1) : 0 < (incidences A w).card := by
  obtain ⟨v,hv,he⟩ := mem_biUnion.mp hw
  exact card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,he⟩⟩

def Lone (A : Finset (Gain C (arcInputs m))) (i : Fin (m*m)) (g : Fin C.size) :=
  i ∈ omitted A ∧ i ∉ refund A ∧ incidences A (.input i) = {.gate g}

namespace Lone

variable (a : Lone A i g)
include a

lemma entry : Wire.gate g ∈ incoming A ∧ Reads C i g :=
  mem_filter.mp (show Wire.gate g ∈ incidences A (.input i) by rw [a.2.2];simp)

lemma safe : Safe A 1 (.input i) := by
  apply safe_input (d:=0) (info a.1).2.2
  intro h
  have : Wire.input i ∈ incidences A (.input i) := mem_filter.mpr ⟨h,mem_singleton_self _⟩
  rw [a.2.2] at this
  simp at this

lemma arm (hr : Reads C i r) (ne : r ≠ g) (f : Frame A) : Arm A i r := by
  have hu := (info a.1).2.2
  have hn : Wire.gate r ∉ incoming A := by
    intro h
    have hh : Wire.gate r ∈ incidences A (.input i) := mem_filter.mpr ⟨h,hr⟩
    rw [a.2.2,mem_singleton] at hh
    exact ne (Wire.gate.inj hh)
  have hi : Wire.gate r ∉ inside A := by
    intro h
    have he : Wire.input i ∈ externalWires A := mem_sdiff.mpr
      ⟨mem_biUnion.mpr ⟨r,gate_inside.mp h,hr⟩,mt input_inside.mp hu⟩
    have hh : Wire.input i ∈ incidences A (.input i) :=
      mem_filter.mpr ⟨mem_union_left _ (mem_union_left _ he),mem_singleton_self _⟩
    rw [a.2.2] at hh
    simp at hh
  refine ⟨f,(info a.1).1,hu,hr,⟨g,ne,a.entry.2⟩,fun {_} => a.safe.gate,away hi ?_⟩
  intro d hd
  rw [show d = 0 by omega]
  exact hn

end Lone

end QGCT.Quantum.Reclaim
