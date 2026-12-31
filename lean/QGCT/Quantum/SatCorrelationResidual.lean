module

public import QGCT.Quantum.SatCorrelationPublic

/-!
# A simultaneous charge for reused gates and unsupplied output
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatCorrelation

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}
/-- All shared gate values. An unshared output is deliberately left
unobserved, so a residual decision can remain even on the full record. -/
def signals (C : Circuit signature L 1) : Finset (Pins C) := (shared C).image Wire.gate

def paid (C : Circuit signature L 1) (e : BitString n → BitString L)
    (R : Finset (Pins C)) :=
  ∑ g, if Wire.gate g ∈ R then cost C e R (.gate g) else 0

/-- Simultaneous charge for the selected gates and the unsupplied
remainder of the output. Dead gates and arbitrary sharing are allowed. -/
theorem split_cost (C : Circuit signature L 1) (e : BitString n → BitString L)
    (R : Finset (Pins C)) : paid C e R + debit C e R (C.outputs 0) ≤ reads C e + excess C e R := by
  let b := debit C e R
  have he : (∑ i, uses C (.input i) * b (.input i)) +
      (∑ g, uses C (.gate g) * b (.gate g)) =
      (∑ g, cost C e R (.gate g)) + b (C.outputs 0) := by
    rw [sum_uses]
    exact congrArg (· + b (C.outputs 0)) (sum_congr rfl fun g _ => by rw [cost];rfl)
  have hi : ∑ i, uses C (.input i) * b (.input i) ≤ reads C e := by
    refine sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
    unfold b debit
    split
    · omega
    rw [cost]
  have hg : ∑ g, uses C (.gate g) * b (.gate g) ≤
      excess C e R + ∑ g, b (.gate g) := by
    rw [excess,← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    exact (Nat.mul_le_mul_right _ (show uses C (.gate g) ≤ uses C (.gate g) - 1 + 1
      by omega)).trans_eq (by rw [Nat.add_mul,Nat.one_mul])
  have ht : paid C e R + ∑ g, b (.gate g) = ∑ g, cost C e R (.gate g) := by
    rw [paid,← sum_add_distrib]
    exact sum_congr rfl fun g _ => by by_cases h : Wire.gate g ∈ R <;> simp [b,debit,h]
  change paid C e R + b (C.outputs 0) ≤ _
  omega

lemma split_shared (hs : signals C ⊆ R) :
    paid C e R + debit C e R (C.outputs 0) ≤ reads C e := by
  have hz : excess C e R = 0 := by
    refine sum_eq_zero fun g _ => ?_
    by_cases h : g ∈ shared C
    · have hm : Wire.gate g ∈ R := hs (mem_image_of_mem _ h)
      rw [debit,ite_eq_left hm,Nat.mul_zero]
    have ht := mt (mem_shared _).mpr h
    rw [show uses C (.gate g) - 1 = 0 by omega,Nat.zero_mul]
  simpa only [hz,add_zero] using split_cost C e R

lemma shared_price (hs : signals C ⊆ R) (v : Pins C) :
    debit C e R v ≤ max 1 (reads C e) := by
  unfold debit
  split
  · omega
  cases v with
  | input i =>
    rw [cost]
    unfold inputCost
    split <;> omega
  | gate g =>
    let U := insert (Wire.gate g) R
    have h : signals C ⊆ U := hs.trans (subset_insert _ _)
    have hu : cost C e R (.gate g) ≤ paid C e U := by
      have he := single_le_sum (s:=univ) (f:=fun j : Fin C.size =>
        if Wire.gate j ∈ U then cost C e U (.gate j) else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ g)
      rw [ite_eq_left (show Wire.gate g ∈ U from mem_insert_self _ _),
        insert_stable le_rfl] at he
      exact he
    have hz := split_shared (e:=e) h
    omega

end QGCT.Quantum.SatCorrelation
