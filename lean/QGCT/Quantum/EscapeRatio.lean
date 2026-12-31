module

public import QGCT.Quantum.EscapeHamiltonian

/-!
# Directed Hamiltonicity needs at least 3 + 1/43 gates per bit eventually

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

theorem hamiltonian_escape_ratio :
    ∀ᶠ m : ℕ in atTop, (3:ℝ) + 1/43 ≤
      (complexity interpretation (single (directedHamiltonian m)) : ℝ)/(m:ℝ)^2 := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop (Escape.cutoff 1000000000000)] with m hm ht
  have h := Escape.minimum rfl ht
  have h' : ((3:ℝ)*43+1)*(m*m:ℝ) ≤
      43*(complexity interpretation (single (directedHamiltonian m)) : ℝ) := by
    exact_mod_cast h
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  exact (le_div_iff₀ (sq_pos_of_pos hm')).mpr (by linarith only [h'])

theorem hamiltonian_escape_all_circuits :
    ∀ᶠ m : ℕ in atTop, ∀ C : Circuit signature (m*m) 1,
      C.Computes interpretation (single (directedHamiltonian m)) →
        (3:ℝ) + 1/43 ≤ (C.size:ℝ)/(m:ℝ)^2 := by
  filter_upwards [hamiltonian_escape_ratio] with m hm C hc
  exact hm.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast complexity_le_of_computes C hc) (sq_nonneg _))

end QGCT.Quantum
