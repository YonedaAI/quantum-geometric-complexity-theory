module

public import QGCT.Quantum.FrontierSurplus

/-!
# Each paid gate has an internal incident wire

An input fixed by a gain belongs to its two coordinates. A gate fixed
by a gain belongs to the covered set. If a paid gate has no operand
of either kind, every one of its consumers must be covered.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus QGCT.Quantum.Localize

namespace QGCT.Quantum.Frontier

variable {n m d : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {A : Finset (Gain C E)} {g h : Fin C.size} {w : Wire n C.size}

def inside (A : Finset (Gain C E)) : Finset (Wire n C.size) :=
  (covered A).image Wire.gate ∪ (used A).image Wire.input

@[simp] lemma gate_inside : Wire.gate g ∈ inside A ↔ g ∈ covered A := by simp [inside]

@[simp] lemma input_inside {i : Fin n} :
    Wire.input i ∈ inside A ↔ i ∈ used A := by simp [inside]

lemma fixed_inside {p : Gain C E} {b : Bool} (hp : p ∈ A)
    (h : Fixed C p.i p.j p.b w b) : w ∈ inside A := by
  cases w with
  | gate g => exact gate_inside.mpr (mem_union_right _ (mem_locked.mpr ⟨p,hp,b,h⟩))
  | input i =>
    refine input_inside.mpr (subset_biUnion_of_mem Gain.labels hp ?_)
    by_contra hn
    simp only [Gain.labels,mem_insert,mem_singleton,not_or] at hn
    let x (t : Fin n) := if t=i then !b else p.b
    have he : x i = b := h x (ite_eq_right (Ne.symm hn.1)) (ite_eq_right (Ne.symm hn.2))
    simp [x] at he

def isolated (A : Finset (Gain C E)) :=
  (spent A).filter (fun g => Disjoint (args C g) (inside A) ∧ 0 < signature.Arity (C.program.lines g).op)

lemma isolated_after (hn : Normal C) (hg : g ∈ isolated A) :
    ∃ h ∈ covered A, Wire.gate g ∈ args C h := by
  obtain ⟨hs,hd,hbin⟩ := mem_filter.mp hg
  obtain ⟨p,hp,he⟩ := mem_biUnion.mp hs
  have hdead : g ∈ p.dead := by
    by_contra h'
    obtain ⟨w,hw,b,hb⟩ := p.saved g he h'
    exact disjoint_left.mp hd hw (fixed_inside hp hb)
  obtain ⟨h,eh⟩ := hn.successor g hbin (p.out g hdead)
  exact ⟨h,mem_union_right _ (mem_locked.mpr ⟨p,hp,p.sealed _ hdead h eh⟩),eh⟩

end QGCT.Quantum.Frontier
