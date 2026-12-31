module

public import QGCT.Quantum.SatNeighborMoment

/-!
# Residual formula prices of arbitrary wires in an actual shared DAG
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatNeighbor

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum
open scoped Classical BigOperators

variable {n L : ℕ} {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}
    {P Q : Finset (BitString n)}
open QGCT.Quantum.Unbranched

variable {C : Circuit signature L 1} {R : Finset (Pins C)} {v w : Pins C}
    {e : BitString n → BitString L}

lemma insert_stable (h : w.rank ≤ v.rank) :
    cost C e (insert v R) w = cost C e R w := by
  induction w using C.program.wire_induction with
  | input i => rw [cost,cost]
  | gate g ih =>
    rw [cost,cost]
    refine sum_congr rfl fun a _ => ?_
    have ht := lt_of_lt_of_le (C.program.rank_lt_of_lines_eq g rfl a) h
    have he : (C.program.lines g).wires a ≠ v := by
      intro hw
      exact (lt_irrefl _) (hw ▸ ht)
    simp only [mem_insert,he,false_or,ih a ht.le]

lemma extended_roots {R : Finset (Pins C)} (hs : roots C ⊆ R)
    (hi : ∀ i, Wire.input i ∈ R → Wire.input i ∈ roots C) :
    (∑ w ∈ R, cost C e R w) ≤ reads C e := by
  have hu (i : Fin L) (h : Wire.input i ∈ R) : 1 ≤ uses C (.input i) := by
    have ht := hi i h
    simp [roots] at ht
    rw [uses,ite_eq_left ht]
    omega
  have hz : excess C e R = 0 := by
    refine sum_eq_zero fun g _ => ?_
    by_cases h : g ∈ shared C
    · have hm : Wire.gate g ∈ R := hs (mem_insert_of_mem (mem_image_of_mem _ h))
      rw [debit,ite_eq_left hm,Nat.mul_zero]
    have ht := mt (mem_shared _).mpr h
    rw [show uses C (.gate g) - 1 = 0 by omega,Nat.zero_mul]
  simpa only [hz,add_zero] using charge (e:=e) (hs (mem_insert_self _ _)) hu

lemma gate_segment (C : Circuit signature L 1) (e : BitString n → BitString L) (g : Fin C.size) :
    cost C e (roots C) (.gate g) ≤ reads C e := by
  let R := insert (Wire.gate g) (roots C)
  rw [← insert_stable (v:=.gate g) le_rfl]
  exact (single_le_sum (f:=cost C e R) (fun _ _ => Nat.zero_le _)
    (show Wire.gate g ∈ R from mem_insert_self _ _)).trans
    (extended_roots (subset_insert _ _) (fun i h => (mem_insert.mp h).resolve_left (by simp)))

/-- Every segment of a preprocessor has leaf price at most the total
number of projected reads. An unread raw input costs at most one. -/
theorem debit_bound (C : Circuit signature L 1) (e : BitString n → BitString L) (w : Pins C) :
    debit C e (roots C) w ≤ max 1 (reads C e) := by
  unfold debit
  split
  · exact Nat.zero_le _
  cases w with
  | input i =>
    rw [cost]
    refine le_trans ?_ (le_max_left _ _)
    unfold inputCost
    split <;> omega
  | gate g => exact (gate_segment C e g).trans (le_max_right _ _)

/-- Even the chosen wire may depend on the complete transcript. Gates
already present in the transcript have zero residual cost. -/
lemma wire_offer (hp : Projection e) (s : (↥R → Bool) → Pins C) :
    Signals (record C e R) (fun x => observe C e (s (record C e R x)) x)
      (fun i => debit C e R (s i)) := by
  intro i
  dsimp only
  by_cases h : s i ∈ R
  · refine ⟨.const (i ⟨_,h⟩),by simp [debit,h],fun x hx => ?_⟩
    have he := mem_block.mp hx
    rw [he]
    exact (congrFun he ⟨_,h⟩).symm
  obtain ⟨F,hf,he⟩ := segment (C:=C) (R:=R) (w:=s i)
    (A:=block (record C e R) i) hp (fun w hw _ =>
      ⟨i ⟨_,hw⟩,fun x hx => congrFun (mem_block.mp hx) ⟨_,hw⟩⟩)
  refine ⟨F,by rwa [debit,ite_eq_right h],fun x hx => ?_⟩
  rw [mem_block.mp hx]
  exact he x hx

end QGCT.Quantum.SatNeighbor
