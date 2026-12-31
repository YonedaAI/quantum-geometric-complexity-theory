module

public import QGCT.Quantum.FrontierSurplus

/-!
# The full charge including unspent constants
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus QGCT.Quantum.Localize

namespace QGCT.Quantum.Frontier

open QGCT.BooleanSemantics QGCT.Quantum.Scope QGCT.Quantum.Guard
open QGCT.Quantum.Guard.Chart QGCT.Quantum.Guard.Chart.Masks.Anchor.Cut

variable {m k : ℕ} {C : Circuit signature (m*m) 1}
  {A : Finset (Gain C (arcInputs m))}

theorem charge_tight (h : Pack A) (hk : 0 < k)
    (hm : 12*amount k (radius k 6)+24 ≤ m) (hm' : margin k ≤ m-1)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    3*k*(m*(m-1))+k*(A.card+(extra A).card+(leftovers A).card) ≤ (k+3084)*C.size+196*(m*(m-1)) := by
  have hA : 1 < (arcInputs m).card := by
    rw [card_arcInputs]
    exact lt_of_lt_of_le (by decide : 1 < 4*3) (Nat.mul_le_mul (by omega) (by omega))
  obtain ⟨o,ho⟩ := Unbranched.output_gate hc (hamiltonian_resilient (by omega)) hA
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (arcInputs m).card by omega)
  obtain ⟨M⟩ := assignment h a
  obtain ⟨D,hb,he⟩ := chart_tight M h o ho
  have hp := Localize.conserve D hb hk hm (M.computes hc)
  rw [card_arcInputs] at he
  conv at hp => rhs;lhs;lhs;lhs;rhs;rhs;change C.size*12
  have h₀ := Nat.mul_le_mul_left m hm'
  have h₁ := Nat.mul_le_mul_left (27*k+k*3^(k*k)) (show 1 ≤ m by omega)
  unfold margin penalty at h₀
  unfold penalty at hp
  linarith only [hp,Nat.mul_le_mul_left k he,h₀,h₁]

theorem charge (h : Pack A) (hk : 0 < k)
    (hm : 12*amount k (radius k 6)+24 ≤ m) (hm' : margin k ≤ m-1)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    3*k*(m*(m-1))+k*(A.card+(extra A).card) ≤ (k+3084)*C.size+196*(m*(m-1)) :=
  (Nat.add_le_add_left (Nat.mul_le_mul_left k (Nat.le_add_right _ _)) _).trans
    (charge_tight h hk hm hm' hc)

end QGCT.Quantum.Frontier
