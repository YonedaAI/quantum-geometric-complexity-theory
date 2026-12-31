module

public import QGCT.Quantum.ScopeRetain

/-!
# Counting argument slots within a set of gates

Both incidences of a duplicated operand count. Summing by source wire
gives the same weight as summing over gates and their argument places.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum.Scope

variable {n : ℕ} (C : Circuit signature n 1) (B : Finset (Fin C.size))

def slots : Finset C.Slot := B.sigma fun _ => univ

@[simp] lemma mem_slots {p : C.Slot} : p ∈ slots C B ↔ p.1 ∈ B := by simp [slots]

def degree (w : Wire n C.size) := ((slots C B).filter fun p => C.slotWire p = w).card

def flow (v : Wire n C.size → ℕ) :=
  ∑ t ∈ B, ∑ a, v ((C.program.lines t).wires a)

lemma arity (t : Fin C.size) : signature.Arity (C.program.lines t).op ≤ 2 := by
  cases (C.program.lines t).op <;> simp

lemma slots_card : (slots C B).card ≤ 2 * B.card := by
  rw [slots,card_sigma,mul_comm,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun t _ => by simpa using arity C t

lemma degree_pos {w : Wire n C.size} : 0 < degree C B w ↔
    ∃ p : C.Slot, p.1 ∈ B ∧ C.slotWire p = w := by
  simp [degree,card_pos,Finset.Nonempty]

lemma degree_mono {D : Finset (Fin C.size)} (h : D ⊆ B) (w : Wire n C.size) :
    degree C D w ≤ degree C B w := by
  refine card_le_card (filter_subset_filter _ ?_)
  exact fun p hp => (mem_slots _ _).mpr (h ((mem_slots _ _).mp hp))

lemma degree_le (w : Wire n C.size) : degree C B w ≤ C.outDeg w := by
  rw [C.outDeg_eq_card_filter]
  exact card_le_card (filter_subset_filter _ (subset_univ _))

lemma flow_slots (v : Wire n C.size → ℕ) :
    flow C B v = ∑ p ∈ slots C B, v (C.slotWire p) := by
  rw [flow,sum_sigma']
  rfl

lemma flow_sum (v : Wire n C.size → ℕ) :
    flow C B v = (∑ i, degree C B (.input i) * v (.input i)) +
      ∑ g, degree C B (.gate g) * v (.gate g) := by
  have he : flow C B v = ∑ w, degree C B w * v w := by
    rw [flow_slots,← sum_fiberwise (slots C B) C.slotWire (fun p => v (C.slotWire p))]
    apply sum_congr rfl
    intro w _
    rw [degree,← smul_eq_mul,← sum_const]
    exact sum_congr rfl (fun _ h => congrArg _ (mem_filter.mp h).2)
  rw [he,← Equiv.sum_comp (Wire.equiv n C.size).symm,Fintype.sum_sum_type]
  rfl

theorem slot_count :
    (∑ i, degree C B (.input i)) + (∑ g, degree C B (.gate g)) ≤ 2*B.card := by
  have h := flow_sum C B (fun _ => 1)
  rw [flow_slots] at h
  simpa using h.symm.trans_le (show (∑ _ ∈ slots C B, 1) ≤ 2*B.card by simpa using slots_card C B)

lemma gate_flow (v : Fin C.size → ℕ) :
    flow C B (Wire.elim (fun _ => 0) v) = ∑ g, degree C B (.gate g) * v g := by
  simp [flow_sum]

lemma gate_total (C : Circuit signature n 1) :
    (∑ g, C.outDeg (.gate g)) ≤ 2*C.size := by
  have h := C.sum_outDeg_le_of_fanInAtMost C.fanInAtMost_two
  rw [← Equiv.sum_comp (Wire.equiv n C.size).symm,Fintype.sum_sum_type] at h
  exact (Nat.le_add_left _ _).trans h

lemma input_total (C : Circuit signature n 1) :
    (∑ i, C.outDeg (.input i)) ≤ 2*C.size := by
  have h := C.sum_outDeg_le_of_fanInAtMost C.fanInAtMost_two
  rw [← Equiv.sum_comp (Wire.equiv n C.size).symm,Fintype.sum_sum_type] at h
  exact (Nat.le_add_right _ _).trans h

end QGCT.Quantum.Scope
