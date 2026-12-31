module

public import QGCT.Quantum.ScopeProof

/-!
# The piece bound for unrestricted directed Hamiltonicity circuits

All argument slots are counted, with no restrictions on reuse, gate
order or depth. The local accounting is applied after dead gates have
been removed. The original circuit can only be larger.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics (directedHamiltonian)

namespace QGCT.Quantum

open Scope Scope.Masking.Anchors

variable {m k : ℕ} {C : Circuit signature (m*m) 1}

theorem hamiltonian_piece_tradeoff (hk : 2 ≤ k) (hm : 12*scale k+24 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    14*k*(m*(m-1)) ≤ (6*k+60)*C.size + 11*k + 4*k*loss k m := by
  obtain ⟨D,hn,hsize,h,_⟩ := C.exists_noDeadGates
  have hc' : D.Computes interpretation (single (directedHamiltonian m)) :=
    fun x => (h interpretation x).trans (hc x)
  have hA : 1 < (arcInputs m).card := by
    rw [card_arcInputs]
    exact lt_of_lt_of_le (by decide : 1 < 4*3) (Nat.mul_le_mul (by omega) (by omega))
  obtain ⟨B⟩ := masking hc' (hamiltonian_resilient (by omega)) hA
  obtain ⟨Z⟩ := B.anchors (show 0 < k by omega)
  have hb := Z.scaled_count hk hn hc' (hamiltonian_resilient (by omega))
    (Z.routing_bound hk hm hc')
  rw [card_arcInputs] at hb
  exact hb.trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ hsize) _) _)

theorem hamiltonian_piece_complexity (hk : 2 ≤ k) (hm : 12*scale k+24 ≤ m) :
    14*k*(m*(m-1)) ≤
      (6*k+60)*complexity interpretation (single (directedHamiltonian m)) +
        11*k + 4*k*loss k m := by
  obtain ⟨C,hc,hs⟩ := exists_computes_size_eq_complexity
    (I := interpretation) (f := single (directedHamiltonian m))
  rw [← hs]
  exact hamiltonian_piece_tradeoff hk hm hc

end QGCT.Quantum
