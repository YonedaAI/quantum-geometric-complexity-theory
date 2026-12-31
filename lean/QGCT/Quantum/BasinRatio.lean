module

public import QGCT.Quantum.BasinHamiltonian

/-!
# Directed Hamiltonicity needs every coefficient below 3 + 5/172 eventually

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


/-- All coefficients strictly below 3 + 5/172 hold eventually. -/
theorem hamiltonian_basin_eventually {r : ℝ} (hr : r < 3+5/172) :
    ∀ᶠ m : ℕ in atTop, r ≤
      (complexity interpretation (single (directedHamiltonian m)) : ℝ)/(m:ℝ)^2 := by
  have hp : 0 < 1042-344*r := by linarith only [hr]
  obtain ⟨n,hn⟩ := exists_nat_gt ((18430020*r+67188)/(1042-344*r))
  let k := n+42
  have hk : 42 ≤ k := Nat.le_add_left _ _
  have ht : 18430020*r+67188 < k*(1042-344*r) :=
    (div_lt_iff₀ hp).mp (hn.trans_le (by exact_mod_cast (show n ≤ k from Nat.le_add_right _ _)))
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop (Escape.cutoff k)] with m hm h
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  have h' : (1042:ℝ)*k*(m*m) ≤ (344*k+18430020)*
      (complexity interpretation (single (directedHamiltonian m)) : ℝ)+67188*(m*m:ℝ) := by
    exact_mod_cast Basin.minimum hk h
  apply (le_div_iff₀ (sq_pos_of_pos hm')).mpr
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 344*k+18430020 by positivity)
  linarith only [h',mul_lt_mul_of_pos_right ht (sq_pos_of_pos hm')]

theorem hamiltonian_basin_circuits_eventually {r : ℝ} (hr : r < 3+5/172) :
    ∀ᶠ m : ℕ in atTop, ∀ C : Circuit signature (m*m) 1,
      C.Computes interpretation (single (directedHamiltonian m)) →
        r ≤ (C.size:ℝ)/(m:ℝ)^2 := by
  filter_upwards [hamiltonian_basin_eventually hr] with m hm C hc
  exact hm.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast complexity_le_of_computes C hc) (sq_nonneg _))

theorem hamiltonian_basin_ratio :
    ∀ᶠ m : ℕ in atTop, (3:ℝ) + 1/35 ≤
      (complexity interpretation (single (directedHamiltonian m)) : ℝ)/(m:ℝ)^2 := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop (Escape.cutoff 1000000000000)] with m hm ht
  have h := Basin.explicit rfl ht
  have h' : ((3:ℝ)*35+1)*(m*m:ℝ) ≤
      35*(complexity interpretation (single (directedHamiltonian m)) : ℝ) := by
    exact_mod_cast h
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  exact (le_div_iff₀ (sq_pos_of_pos hm')).mpr (by linarith only [h'])

theorem hamiltonian_basin_all_circuits :
    ∀ᶠ m : ℕ in atTop, ∀ C : Circuit signature (m*m) 1,
      C.Computes interpretation (single (directedHamiltonian m)) →
        (3:ℝ) + 1/35 ≤ (C.size:ℝ)/(m:ℝ)^2 := by
  filter_upwards [hamiltonian_basin_ratio] with m hm C hc
  exact hm.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast complexity_le_of_computes C hc) (sq_nonneg _))

end QGCT.Quantum
