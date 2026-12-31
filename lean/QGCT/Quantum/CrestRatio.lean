module

public import QGCT.Quantum.CrestHamiltonian

/-!
# Directed Hamiltonicity needs every coefficient below 19/5 eventually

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

/-- All coefficients strictly below 19/5 hold eventually. -/
theorem hamiltonian_crest_eventually {r : ℝ} (hr : r < 19/5) :
    ∀ᶠ m : ℕ in atTop, r ≤
      (complexity interpretation (single (directedHamiltonian m)) : ℝ)/(m:ℝ)^2 := by
  have hp : 0 < 19-5*r := by linarith only [hr]
  obtain ⟨n,hn⟩ := exists_nat_gt ((48500000000*r+57000000019)/(19-5*r))
  let k := n+1
  have hk : 1 ≤ k := Nat.le_add_left _ _
  have ht : 48500000000*r+57000000019 < k*(19-5*r) :=
    (div_lt_iff₀ hp).mp (hn.trans_le (by exact_mod_cast (show n ≤ k from Nat.le_add_right _ _)))
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop (Crest.cutoff k)] with m hm h
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  have h' : (19:ℝ)*k*(m*m) ≤ (5*k+48500000000)*
      (complexity interpretation (single (directedHamiltonian m)) : ℝ)+57000000019*(m*m:ℝ) := by
    exact_mod_cast Crest.minimum hk h
  apply (le_div_iff₀ (sq_pos_of_pos hm')).mpr
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 5*k+48500000000 by positivity)
  linarith only [h',mul_lt_mul_of_pos_right ht (sq_pos_of_pos hm')]

theorem hamiltonian_crest_circuits_eventually {r : ℝ} (hr : r < 19/5) :
    ∀ᶠ m : ℕ in atTop, ∀ C : Circuit signature (m*m) 1,
      C.Computes interpretation (single (directedHamiltonian m)) →
        r ≤ (C.size:ℝ)/(m:ℝ)^2 := by
  filter_upwards [hamiltonian_crest_eventually hr] with m hm C hc
  exact hm.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast complexity_le_of_computes C hc) (sq_nonneg _))

theorem hamiltonian_crest_ratio :
    ∀ᶠ m : ℕ in atTop, (379:ℝ)/100 ≤
      (complexity interpretation (single (directedHamiltonian m)) : ℝ)/(m:ℝ)^2 := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop (Crest.cutoff 100000000000000)] with m hm ht
  have h := Crest.explicit rfl ht
  have h' : (379:ℝ)*(m*m:ℝ) ≤
      100*(complexity interpretation (single (directedHamiltonian m)) : ℝ) := by
    exact_mod_cast h
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  exact (le_div_iff₀ (sq_pos_of_pos hm')).mpr (by linarith only [h'])

theorem hamiltonian_crest_all_circuits :
    ∀ᶠ m : ℕ in atTop, ∀ C : Circuit signature (m*m) 1,
      C.Computes interpretation (single (directedHamiltonian m)) →
        (379:ℝ)/100 ≤ (C.size:ℝ)/(m:ℝ)^2 := by
  filter_upwards [hamiltonian_crest_ratio] with m hm C hc
  exact hm.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast complexity_le_of_computes C hc) (sq_nonneg _))

end QGCT.Quantum
