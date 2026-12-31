module

public import QGCT.Quantum.CanopyHamiltonian

/-!
# Directed Hamiltonicity needs every coefficient below 3 + 5/32 eventually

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


/-- All coefficients strictly below 3 + 5/32 hold eventually. -/
theorem hamiltonian_canopy_eventually {r : ℝ} (hr : r < 3+5/32) :
    ∀ᶠ m : ℕ in atTop, r ≤
      (complexity interpretation (single (directedHamiltonian m)) : ℝ)/(m:ℝ)^2 := by
  have hp : 0 < 101-32*r := by linarith only [hr]
  obtain ⟨n,hn⟩ := exists_nat_gt ((360435*r+5027)/(101-32*r))
  let k := n+1
  have hk : 1 ≤ k := Nat.le_add_left _ _
  have ht : 360435*r+5027 < k*(101-32*r) :=
    (div_lt_iff₀ hp).mp (hn.trans_le (by exact_mod_cast (show n ≤ k from Nat.le_add_right _ _)))
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop (Canopy.cutoff k)] with m hm h
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  have h' : (101:ℝ)*k*(m*m) ≤ (32*k+360435)*
      (complexity interpretation (single (directedHamiltonian m)) : ℝ)+5027*(m*m:ℝ) := by
    exact_mod_cast Canopy.minimum hk h
  apply (le_div_iff₀ (sq_pos_of_pos hm')).mpr
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 32*k+360435 by positivity)
  linarith only [h',mul_lt_mul_of_pos_right ht (sq_pos_of_pos hm')]

theorem hamiltonian_canopy_circuits_eventually {r : ℝ} (hr : r < 3+5/32) :
    ∀ᶠ m : ℕ in atTop, ∀ C : Circuit signature (m*m) 1,
      C.Computes interpretation (single (directedHamiltonian m)) →
        r ≤ (C.size:ℝ)/(m:ℝ)^2 := by
  filter_upwards [hamiltonian_canopy_eventually hr] with m hm C hc
  exact hm.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast complexity_le_of_computes C hc) (sq_nonneg _))

theorem hamiltonian_canopy_ratio :
    ∀ᶠ m : ℕ in atTop, (3:ℝ) + 1/7 ≤
      (complexity interpretation (single (directedHamiltonian m)) : ℝ)/(m:ℝ)^2 := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop (Canopy.cutoff 1000000000000)] with m hm ht
  have h := Canopy.explicit rfl ht
  have h' : ((3:ℝ)*7+1)*(m*m:ℝ) ≤
      7*(complexity interpretation (single (directedHamiltonian m)) : ℝ) := by
    exact_mod_cast h
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  exact (le_div_iff₀ (sq_pos_of_pos hm')).mpr (by linarith only [h'])

theorem hamiltonian_canopy_all_circuits :
    ∀ᶠ m : ℕ in atTop, ∀ C : Circuit signature (m*m) 1,
      C.Computes interpretation (single (directedHamiltonian m)) →
        (3:ℝ) + 1/7 ≤ (C.size:ℝ)/(m:ℝ)^2 := by
  filter_upwards [hamiltonian_canopy_ratio] with m hm C hc
  exact hm.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast complexity_le_of_computes C hc) (sq_nonneg _))

end QGCT.Quantum
