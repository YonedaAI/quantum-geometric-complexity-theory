module

public import QGCT.Quantum.GroveLocal

/-!
# Charging all new payments on variable pin sets

The added explanations are installed on the original twelve-site
expansion. Its constant overhead affects only the error term.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Grove

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Guard
open QGCT.Quantum.Localize QGCT.Quantum.Frontier
open QGCT.Quantum.Tripod (Preset Redundant)

variable {m k t : ℕ} {C : Circuit signature (m*m) 1}
    {A : Finset (Gain C (arcInputs m))} {g h : Fin C.size}
    {T : Finset (Fin (m*m))} {H : Finset (Fin C.size)}
    {M : Assignment A}

open scoped Classical

open QGCT.Quantum.Guard.Chart QGCT.Quantum.Guard.Chart.Masks.Anchor.Cut

def depth (k : ℕ) := amount k (radius k k)
def margin (k : ℕ) := 27*k+k*penalty k (radius k k) 1
def cutoff (k : ℕ) := Escape.cutoff k + (12*depth k+24) + (margin k+1)

theorem Additions.charge (D : Additions M k T H) (a : Pack A)
    (hk : 6 ≤ k) (hm : cutoff k ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    3*k*(m*(m-1))+k*(A.card+(leftovers A).card+H.card) ≤
    (k+3084)*C.size+196*(m*(m-1))+3*k*T.card := by
  unfold cutoff at hm
  have hh : 12*depth k+24 ≤ m := by omega
  have hA : 1 < (arcInputs m).card := by
    rw [card_arcInputs]
    exact lt_of_lt_of_le (by decide : 1 < 4*3) (Nat.mul_le_mul (by omega) (by omega))
  obtain ⟨o,ho⟩ := Unbranched.output_gate hc (hamiltonian_resilient (by omega)) hA
  obtain ⟨L,hb,he⟩ := D.budget a hk o ho
  have hp := Localize.conserve L hb (by omega : 0 < k) hh (M.computes hc)
  have h₀ := Nat.mul_le_mul_left m (show margin k ≤ m-1 by omega)
  have h₁ := Nat.mul_le_mul_left (27*k+k*3^(k*k)) (show 1 ≤ m by omega)
  unfold margin penalty at h₀
  unfold penalty at hp
  have hs : M.circuit.size = C.size*12 := rfl
  linarith only [hp,hs,h₀,h₁,Nat.mul_le_mul_left k he]

end QGCT.Quantum.Grove
