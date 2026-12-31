module

public import QGCT.Quantum.PinCutHamiltonian

/-!
# Directed Hamiltonicity needs at least 3 + 1/39 gates per bit eventually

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


/-- All coefficients strictly below 3 + 1/38 hold eventually. -/
theorem hamiltonian_pincut_eventually {r : ℝ} (hr : r < 3+1/38) :
    ∀ᶠ m : ℕ in atTop, r ≤
      (complexity interpretation (single (directedHamiltonian m)) : ℝ)/(m:ℝ)^2 := by
  have hp : 0 < 460-152*r := by linarith only [hr]
  obtain ⟨n,hn⟩ := exists_nat_gt ((8104770*r+29564)/(460-152*r))
  let k := n+42
  have hk : 42 ≤ k := Nat.le_add_left _ _
  have ht : 8104770*r+29564 < k*(460-152*r) :=
    (div_lt_iff₀ hp).mp (hn.trans_le (by exact_mod_cast (show n ≤ k from Nat.le_add_right _ _)))
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop (Escape.cutoff k)] with m hm h
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  have h' : (460:ℝ)*k*(m*m) ≤ (152*k+8104770)*
      (complexity interpretation (single (directedHamiltonian m)) : ℝ)+29564*(m*m:ℝ) := by
    exact_mod_cast PinCut.minimum hk h
  apply (le_div_iff₀ (sq_pos_of_pos hm')).mpr
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 152*k+8104770 by positivity)
  linarith only [h',mul_lt_mul_of_pos_right ht (sq_pos_of_pos hm')]

theorem hamiltonian_pincut_ratio :
    ∀ᶠ m : ℕ in atTop, (3:ℝ) + 1/39 ≤
      (complexity interpretation (single (directedHamiltonian m)) : ℝ)/(m:ℝ)^2 := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop (Escape.cutoff 1000000000000)] with m hm ht
  have h := PinCut.explicit rfl ht
  have h' : ((3:ℝ)*39+1)*(m*m:ℝ) ≤
      39*(complexity interpretation (single (directedHamiltonian m)) : ℝ) := by
    exact_mod_cast h
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  exact (le_div_iff₀ (sq_pos_of_pos hm')).mpr (by linarith only [h'])

theorem hamiltonian_pincut_all_circuits :
    ∀ᶠ m : ℕ in atTop, ∀ C : Circuit signature (m*m) 1,
      C.Computes interpretation (single (directedHamiltonian m)) →
        (3:ℝ) + 1/39 ≤ (C.size:ℝ)/(m:ℝ)^2 := by
  filter_upwards [hamiltonian_pincut_ratio] with m hm C hc
  exact hm.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast complexity_le_of_computes C hc) (sq_nonneg _))

end QGCT.Quantum
