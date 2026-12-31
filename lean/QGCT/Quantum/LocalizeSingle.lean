module

public import QGCT.Quantum.LocalizeCharge
public import QGCT.Quantum.LocalizeSelect
public import QGCT.Quantum.SurplusSingle

/-!
# A linear charge for single readers

After reserving a matching of late controls, at least one fifth of the
remaining early data can use a common programmable address.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Localize

open QGCT.BooleanSemantics QGCT.Quantum.Shield

variable {m k : ℕ} {C : Circuit signature (m*m) 1}

def overhead (k m : ℕ) : ℕ := (16*Bridge.capacity (cost k)+8)*m+2581

theorem binary_charge (hk : 0 < k) (hm : 12*cost k+30 ≤ m) (ht : threshold k ≤ m)
    (hv : 21*(Bridge.capacity (cost k)+3) ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    {S : Finset (Fin (m*m))} (R : Readers C S) (hS : S ⊆ arcInputs m)
    (hb : ∀ i, Bridge.Binary (C.program.lines (R.marker i)).op) :
    15*k*(m*(m-1))+k*S.card ≤
      5*((k+257)*C.size+196*(m*(m-1)))+k*overhead k m := by
  by_cases hs : (8*Bridge.capacity (cost k)+4)*m < S.card
  · have hs' : 1 < S.card := lt_trans (lt_of_lt_of_le (by decide : 1 < 4*30)
      (Nat.mul_le_mul (by omega) (by omega))) hs
    have hr : Resilient (directedHamiltonian m) S 1 :=
      fun i hi => hamiltonian_resilient (by omega) i (hS hi)
    obtain ⟨W,hw,hW,L,hL,he,hl⟩ := select R (R.marker_injective hc hr hs') hS hv hs
    have h := Bridge.charge_in hk hm ht hc R hS hs' hb hw (vertices_internal W) hL he hl
    unfold overhead
    linarith only [h,Nat.mul_le_mul_left k hW,hk,Nat.zero_le W.card]
  have h := Bridge.nonbinary hk hm ht hc
  have hs' : S.card ≤ overhead k m :=
    (le_of_not_gt hs).trans ((Nat.mul_le_mul_right m (show 8*Bridge.capacity (cost k)+4 ≤
      16*Bridge.capacity (cost k)+8 by omega)).trans (Nat.le_add_right _ _))
  linarith only [h,Nat.mul_le_mul_left k hs',Nat.zero_le (k*(Bridge.unary C).card)]

theorem single_charge (hk : 0 < k) (hm : 12*cost k+30 ≤ m) (ht : threshold k ≤ m)
    (hv : 21*(Bridge.capacity (cost k)+3) ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    15*k*(m*(m-1))+k*(Bridge.singles C).card ≤
      5*((k+257)*C.size+196*(m*(m-1)))+k*(Bridge.unary C).card+k*overhead k m := by
  by_cases hs : 1 < (Bridge.singles C).card
  · obtain ⟨B,hB,hcard,F,hf⟩ := binary_part (by omega) hc hs
    have h := binary_charge hk hm ht hv hc F hB hf
    linarith only [h,Nat.mul_le_mul_left k hcard]
  have hs' : (Bridge.singles C).card ≤ overhead k m := by unfold overhead; omega
  linarith only [Bridge.nonbinary hk hm ht hc,Nat.mul_le_mul_left k hs',
    Nat.zero_le (k*(Bridge.unary C).card)]

end QGCT.Quantum.Localize
