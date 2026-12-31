module

public import QGCT.Quantum.BeaconSingle

/-!
# Single readers add their full density to the lower bound

The input consists of all m² entries of the directed adjacency
matrix, including the diagonal. Every gate in the shared De Morgan
circuit costs one, regardless of fanout. No regularity hypothesis
on the implementation is needed.
-/

@[expose] public section

noncomputable section

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Filter
open QGCT.BooleanSemantics (directedHamiltonian)

namespace QGCT.Quantum



/-- Every nonloop entry all of whose uses are in just one gate adds
one asymptotic gate to the three-per-input estimate. -/
theorem hamiltonian_single_reader_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ C : Circuit signature (m*m) 1,
      C.Computes interpretation (single (directedHamiltonian m)) →
        (3-ε) + ((Bridge.singles C).card:ℝ)/(m:ℝ)^2 ≤ (C.size:ℝ)/(m:ℝ)^2 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (222248/ε)
  let k := n+1
  have hk : 0 < k := Nat.succ_pos _
  have ht : 222248 < (k:ℝ)*ε :=
    (div_lt_iff₀ hε).mp (hn.trans_le (by exact_mod_cast (show n ≤ k from Nat.le_succ _)))
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop (Promised.cutoff k)] with m hm h C hc
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  have hs : ((Bridge.singles C).card:ℝ) ≤ (m:ℝ)^2 := by
    rw [sq]
    exact_mod_cast ((Finset.card_le_univ (Bridge.singles C)).trans_eq (Fintype.card_fin _))
  have hf : (3:ℝ)*k*(m*m)+k*(Bridge.singles C).card ≤
      (k+55512)*(C.size:ℝ)+200*(m*m) := by
    exact_mod_cast Beacon.finite hk h hc
  have hp := sq_pos_of_pos hm'
  apply (le_div_iff₀ hp).mpr
  rw [add_mul,div_mul_cancel₀ _ hp.ne']
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < k+55512 by positivity)
  linarith only [hf,hs,mul_lt_mul_of_pos_right ht hp,mul_pos hε hp]

/-- The limiting lower bound for circuits reading each nonloop entry
at only one gate is four gates per adjacency bit. -/
theorem hamiltonian_single_reader_four {r : ℝ} (hr : r < 4) :
    ∀ᶠ m : ℕ in atTop, ∀ C : Circuit signature (m*m) 1,
      C.Computes interpretation (single (directedHamiltonian m)) →
      Bridge.singles C = arcInputs m → r ≤ (C.size:ℝ)/(m:ℝ)^2 := by
  let ε := (4-r)/2
  have hp : 0 < ε := by unfold ε;linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  filter_upwards [hamiltonian_single_reader_eventually hp,
    eventually_ge_atTop 1,eventually_ge_atTop n] with m h hm ht C hc hs
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  have he : 1 < (m:ℝ)*ε :=
    (div_lt_iff₀ hp).mp (hn.trans_le (by exact_mod_cast ht))
  apply le_trans _ (h C hc)
  rw [hs,card_arcInputs,Nat.cast_mul,Nat.cast_sub hm,Nat.cast_one]
  apply sub_le_iff_le_add'.mp
  apply (le_div_iff₀ (sq_pos_of_pos hm')).mpr
  unfold ε at *
  linarith only [mul_lt_mul_of_pos_right he hm']

end QGCT.Quantum
