module

public import QGCT.Quantum.SatCorrelationCapacity

/-!
# One spectral charge per selected gate with arbitrary reuse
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

variable {I : Type} {θ : BitString n → I} {h : BooleanFunction n}
    {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}
def before (C : Circuit signature L 1) (e : BitString n → BitString L)
    (R : Finset (Pins C)) (v : Pins C) :=
  record C e (R.filter fun u => u.rank < v.rank)

lemma before_signal (hp : Projection e) (R : Finset (Pins C)) (v : Pins C) :
    Signals (before C e R v) (observe C e v) (fun _ => cost C e R v) := by
  intro i
  refine segment hp (fun u hu hr => ?_)
  let a : ↥(R.filter fun u => u.rank < v.rank) := ⟨u,mem_filter.mpr ⟨hu,hr⟩⟩
  exact ⟨i a,fun x hx => congrFun (mem_block.mp hx) a⟩

theorem before_price (hp : Projection e)
    (hw : Residual W (before C e R w) (observe C e w)) (p : BitString n → ℝ) :
    quotient W p ^ 2 ≤ cost C e R w :=
  hw.leaf (before_signal hp _ _) _

theorem residual_price (hp : Projection e)
    (hw : Residual W (record C e R) (observe C e w)) (p : BitString n → ℝ) :
    quotient W p ^ 2 ≤ debit C e R w :=
  hw.leaf (wire_offer hp (fun _ => w)) _

theorem output_price (hp : Projection e)
    (hw : Residual W (record C e R) (response C e)) (p : BitString n → ℝ) :
    quotient W p ^ 2 ≤ debit C e R (C.outputs 0) :=
  residual_price hp hw p

/-- A simultaneous, heterogeneous charge. Every selected gate gets
its own graph and test vector. Its graph can compare inputs agreeing
on all earlier selected gates. A separate graph can inspect the final
decision after all selected values are known. -/
lemma multiple_charge (hp : Projection e)
    (hw : Residual W (record C e R) (response C e)) (p : BitString n → ℝ)
    (V : Fin C.size → BitString n → BitString n → ℝ)
    (q : Fin C.size → BitString n → ℝ)
    (hv : ∀ g : Fin C.size, Wire.gate g ∈ R →
      Residual (V g) (before C e R (.gate g)) (observe C e (.gate g))) :
    (∑ g, if Wire.gate g ∈ R then quotient (V g) (q g)^2 else 0) +
        quotient W p ^ 2 ≤ ((paid C e R + debit C e R (C.outputs 0) : ℕ) : ℝ) := by
  rw [Nat.cast_add,paid,Nat.cast_sum]
  refine add_le_add (sum_le_sum fun g _ => ?_) (output_price hp hw p)
  by_cases h : Wire.gate g ∈ R
  · simpa only [ite_eq_left h] using before_price hp (hv g h) (q g)
  simp [h]

theorem multiple (hp : Projection e)
    (hw : Residual W (record C e R) (response C e)) (p : BitString n → ℝ)
    (V : Fin C.size → BitString n → BitString n → ℝ)
    (q : Fin C.size → BitString n → ℝ)
    (hv : ∀ g : Fin C.size, Wire.gate g ∈ R →
      Residual (V g) (before C e R (.gate g)) (observe C e (.gate g))) :
    (∑ g, if Wire.gate g ∈ R then quotient (V g) (q g)^2 else 0) +
        quotient W p ^ 2 ≤ ((reads C e + excess C e R : ℕ) : ℝ) :=
  (multiple_charge hp hw p V q hv).trans (Nat.cast_le.mpr (split_cost C e R))

/-- Arbitrary fanout is permitted. Select a superset of the reused
gates to remove the expansion term entirely. -/
theorem shared_multiple (hp : Projection e) (hs : signals C ⊆ R)
    (hw : Residual W (record C e R) (response C e)) (p : BitString n → ℝ)
    (V : Fin C.size → BitString n → BitString n → ℝ)
    (q : Fin C.size → BitString n → ℝ)
    (hv : ∀ g : Fin C.size, Wire.gate g ∈ R →
      Residual (V g) (before C e R (.gate g)) (observe C e (.gate g))) :
    (∑ g, if Wire.gate g ∈ R then quotient (V g) (q g)^2 else 0) + quotient W p ^ 2 ≤
      (reads C e : ℝ) :=
  (multiple_charge hp hw p V q hv).trans (Nat.cast_le.mpr (split_shared hs))

theorem unshared_output (hp : Projection e)
    (hw : Residual W (record C e (signals C)) (response C e)) (p : BitString n → ℝ) :
    paid C e (signals C) + quotient W p ^ 2 ≤ (reads C e : ℝ) := by
  refine le_trans ?_ (Nat.cast_le.mpr (split_shared (R:=signals C) (e:=e) (Subset.rfl)))
  rw [Nat.cast_add]
  exact add_le_add_right (output_price hp hw p) _

end QGCT.Quantum.SatCorrelation
