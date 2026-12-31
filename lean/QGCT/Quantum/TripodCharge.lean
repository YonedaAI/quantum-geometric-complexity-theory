module

public import QGCT.Quantum.TripodPlan
public import QGCT.Quantum.PromisedTransmit

/-!
# A charge for mixed local assignments
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Tripod


open scoped Classical
open QGCT.BooleanSemantics QGCT.Quantum.Promised

variable {m k : ℕ} {C : Circuit signature (m*m) 1} {H B : Finset (Fin C.size)}
  {z : BitString (m*m)} {T : Finset (Fin (m*m))}

/-- Six-pin certificates may use different pin sets at different gates.
The unpinned coordinates still require three binary gates per label up
to the chart error. -/
theorem Schedule.charge (S : Schedule C H B z T)
    (hk : 0 < k) (hm : 12*depth k+30 ≤ m) (hm' : Localize.margin k ≤ m-1)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    3*k*(arcInputs m \ T).card ≤ k*(H.filter (Binary C)).card+4626*C.size+196*(m*(m-1)) := by
  have hA : 1 < (arcInputs m).card := by
    rw [card_arcInputs]
    exact lt_of_lt_of_le (by decide : 1 < 4*3) (Nat.mul_le_mul (by omega) (by omega))
  obtain ⟨o,ho⟩ := Unbranched.output_gate hc (hamiltonian_resilient (by omega)) hA
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (arcInputs m).card by omega)
  obtain ⟨D,hD⟩ := S.compile a
  obtain ⟨L,hb,he,hg⟩ := D.chart o ho (arcInputs m)
  have hh := conserve L hb hk hm hm' D.computes
    (always hm _ (fun x _ => congrFun (S.agrees D hD hc) x))
  rw [he] at hh
  have hsize : D.circuit.size = C.size*18 := rfl
  linarith only [hh,hsize,Nat.mul_le_mul_left k hg]

end QGCT.Quantum.Tripod
