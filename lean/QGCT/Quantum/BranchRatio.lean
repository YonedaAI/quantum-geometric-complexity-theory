module

public import QGCT.Quantum.BranchHamiltonian

/-!
# Directed Hamiltonicity needs every coefficient below 11/3 eventually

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

open QGCT.Quantum.Residual

/-- All coefficients strictly below 11/3 hold eventually. -/
theorem hamiltonian_branch_eventually {r : ℝ} (hr : r < 11/3) :
    ∀ᶠ m : ℕ in atTop, r ≤
      (complexity interpretation (single (directedHamiltonian m)) : ℝ)/(m:ℝ)^2 := by
  have hp : 0 < 11-3*r := by linarith only [hr]
  obtain ⟨n,hn⟩ := exists_nat_gt ((670000*r+803011)/(11-3*r))
  let k := n+1
  have hk : 1 ≤ k := Nat.le_add_left _ _
  have ht : 670000*r+803011 < k*(11-3*r) :=
    (div_lt_iff₀ hp).mp (hn.trans_le (by exact_mod_cast (show n ≤ k from Nat.le_add_right _ _)))
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop (Branch.cutoff k)] with m hm h
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  have h' : (11:ℝ)*k*(m*m) ≤ (3*k+670000)*
      (complexity interpretation (single (directedHamiltonian m)) : ℝ)+803011*(m*m:ℝ) := by
    exact_mod_cast Branch.minimum hk h
  apply (le_div_iff₀ (sq_pos_of_pos hm')).mpr
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 3*k+670000 by positivity)
  linarith only [h',mul_lt_mul_of_pos_right ht (sq_pos_of_pos hm')]

theorem hamiltonian_branch_circuits_eventually {r : ℝ} (hr : r < 11/3) :
    ∀ᶠ m : ℕ in atTop, ∀ C : Circuit signature (m*m) 1,
      C.Computes interpretation (single (directedHamiltonian m)) →
        r ≤ (C.size:ℝ)/(m:ℝ)^2 := by
  filter_upwards [hamiltonian_branch_eventually hr] with m hm C hc
  exact hm.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast complexity_le_of_computes C hc) (sq_nonneg _))

theorem hamiltonian_branch_ratio :
    ∀ᶠ m : ℕ in atTop, (366:ℝ)/100 ≤
      (complexity interpretation (single (directedHamiltonian m)) : ℝ)/(m:ℝ)^2 := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop (Branch.cutoff 1000000000000)] with m hm ht
  have h := Branch.explicit rfl ht
  have h' : (366:ℝ)*(m*m:ℝ) ≤
      100*(complexity interpretation (single (directedHamiltonian m)) : ℝ) := by
    exact_mod_cast h
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  exact (le_div_iff₀ (sq_pos_of_pos hm')).mpr (by linarith only [h'])

theorem hamiltonian_branch_all_circuits :
    ∀ᶠ m : ℕ in atTop, ∀ C : Circuit signature (m*m) 1,
      C.Computes interpretation (single (directedHamiltonian m)) →
        (366:ℝ)/100 ≤ (C.size:ℝ)/(m:ℝ)^2 := by
  filter_upwards [hamiltonian_branch_ratio] with m hm C hc
  exact hm.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast complexity_le_of_computes C hc) (sq_nonneg _))

end QGCT.Quantum
