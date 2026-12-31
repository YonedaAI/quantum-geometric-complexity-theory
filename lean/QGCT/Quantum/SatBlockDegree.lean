module

public import QGCT.Quantum.SatBandTop
public import QGCT.Quantum.SatReuseTop

/-!
# Tracking private consumers while appending gates
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatBlock

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L k m d g p b s : ℕ} {e : BitString n → BitString L}
    {f h : BooleanFunction n} {η : ℕ → ℕ}
    {S T : Set (BooleanFunction n)} {A B : Finset (Fin n)} {R : List (BooleanFunction n)}
    {P : Program signature L m} {w : Wire L m}

def fresh (L m : ℕ) : Wire L (m+1) := .gate (Fin.last m)

lemma old_ne (w : Wire L m) : w.castSucc ≠ fresh L m := by
  cases w with
  | input => simp [fresh]
  | gate i => simp [fresh]

lemma cases_wire (v : Wire L (m+1)) : v = fresh L m ∨ ∃ u : Wire L m, v = u.castSucc := by
  cases v with
  | input i => exact Or.inr ⟨.input i,rfl⟩
  | gate j =>
    induction j using Fin.lastCases with
    | last => exact Or.inl rfl
    | cast j => exact Or.inr ⟨.gate j,rfl⟩

def incidence (l : Line signature L m) (w : Wire L m) :=
  ∑ i, if l.wires i = w then (1:ℕ) else 0

def readers (P : Program signature L m) (w : Wire L m) :=
  ∑ i, incidence (P.lines i) w

lemma readers_eq (C : Circuit signature L 1) (w : Wire L C.size) :
    readers C.program w = C.outDeg w := by
  rw [Circuit.outDeg_eq_card_filter,readers]
  unfold incidence
  rw [sum_sigma']
  change (∑ s : C.Slot, if C.slotWire s = w then (1:ℕ) else 0) = _
  simp

lemma incidence_cast (l : Line signature L m) (w : Wire L m) :
    incidence (l.mapWires Wire.Renaming.castSucc) w.castSucc = incidence l w := by
  simp only [incidence,Line.mapWires,Function.comp_apply,Wire.Renaming.castSucc_apply,
    Wire.castSucc_injective.eq_iff]
  congr

lemma incidence_fresh (l : Line signature L m) :
    incidence (l.mapWires Wire.Renaming.castSucc) (fresh L m) = 0 := by
  simp only [incidence,Line.mapWires,Function.comp_apply,Wire.Renaming.castSucc_apply,
    old_ne,ite_false,sum_const_zero]

lemma readers_cast (P : Program signature L m) (l : Line signature L m) (w : Wire L m) :
    readers (P.gate l) w.castSucc = readers P w + incidence l w := by
  unfold readers
  rw [Fin.sum_univ_castSucc]
  simp only [Program.lines_gate_castSucc,Program.lines_gate_last,incidence_cast]

lemma readers_fresh (P : Program signature L m) (l : Line signature L m) :
    readers (P.gate l) (fresh L m) = 0 := by
  unfold readers
  rw [Fin.sum_univ_castSucc]
  simp only [Program.lines_gate_castSucc,Program.lines_gate_last,incidence_fresh,sum_const_zero,
    add_zero]


end QGCT.Quantum.SatBlock
