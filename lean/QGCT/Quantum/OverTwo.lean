module

public import QGCT.Quantum.SharedBound

/-!
# More than two gates per matrix coordinate

The coefficient is a lower bound for the original Boolean predicate
on all m² input bits, including the diagonal. It is linear in the input
length. This result alone gives no superpolynomial lower bound.
-/

@[expose] public section

noncomputable section

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Filter
open QGCT.BooleanSemantics (directedHamiltonian)

namespace QGCT.Quantum

variable {m k : ℕ} {C : Circuit signature (m*m) 1}

theorem hamiltonian_shared_complexity (hk : 1 ≤ k) (hm : 60*k+50 ≤ m) :
    (8470*k+4340)*(m*m) ≤
      (4232*k+4264)*complexity interpretation (single (directedHamiltonian m)) +
      (4200*(2*k+1)*(14*k+12) + 1510*(k+2))*m + (8400*(k+1) + 96*(k+2)) := by
  obtain ⟨C,hc,hs⟩ := exists_computes_size_eq_complexity
    (I := interpretation) (f := single (directedHamiltonian m))
  rw [← hs]
  exact hamiltonian_shared_tradeoff hk hm hc

/-- A concrete all-orders form with an explicit lower-order correction. -/
theorem hamiltonian_finite_bound (m : ℕ) : 2001 * (m*m) ≤
    1000 * complexity interpretation (single (directedHamiltonian m)) + 114000000 * m := by
  by_cases hm : 60*4095+50 ≤ m
  · have h := hamiltonian_shared_complexity (k := 4095) (by decide) hm
    omega
  by_cases hm' : (2*4+1)*(7*4+12)+2 ≤ m
  · have h := hamiltonian_near_two (k := 4) (by decide) hm'
    have := Nat.mul_le_mul_right m (le_of_not_ge hm)
    omega
  have := Nat.mul_le_mul_right m (le_of_not_ge hm')
  omega

/-- An explicit threshold with no additive loss. -/
theorem hamiltonian_over_two (hm : 650000000 ≤ m) : 2001 * (m*m) ≤
    1000 * complexity interpretation (single (directedHamiltonian m)) := by
  have h := hamiltonian_shared_complexity (m := m) (k := 4095) (by decide) (by omega)
  have hsq := Nat.mul_le_mul_right m hm
  omega

theorem hamiltonian_over_two_size (hm : 650000000 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    2001 * (m*m) ≤ 1000 * C.size :=
  (hamiltonian_over_two hm).trans (Nat.mul_le_mul_left _ (complexity_le_of_computes C hc))

/-- Every smaller real coefficient holds eventually. The denominator is
the number of original input bits. No particular input encoding is
assumed for the internal gates. -/
theorem hamiltonian_eventual_ratio (r : ℝ) (hr : r < 8470/4232) :
    ∀ᶠ m : ℕ in atTop, r ≤
      (complexity interpretation (single (directedHamiltonian m)) : ℝ) / (m:ℝ)^2 := by
  have hpos : 0 < 8470-4232*r := by linarith
  obtain ⟨l,hl⟩ := exists_nat_gt ((4264*r-4340)/(8470-4232*r))
  let k := l+1
  have hk : 1 ≤ k := by unfold k; omega
  have hk' : (4264*r-4340)/(8470-4232*r) < (k:ℝ) :=
    hl.trans_le (by exact_mod_cast Nat.le_succ l)
  let a : ℝ := 8470*(k:ℝ)+4340
  let b : ℝ := 4232*(k:ℝ)+4264
  let c : ℝ := 4200*(2*(k:ℝ)+1)*(14*(k:ℝ)+12)+1510*((k:ℝ)+2)
  let d : ℝ := 8400*((k:ℝ)+1)+96*((k:ℝ)+2)
  have hb : 0 < b := by unfold b; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have hgap : 0 < a-b*r := by
    unfold a b
    linarith only [(div_lt_iff₀ hpos).mp hk']
  obtain ⟨N,hN⟩ := exists_nat_gt ((c+d)/(a-b*r))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (60*k+50)] with m hm hmk
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hmpos : 0 < (m:ℝ) := by linarith
  have hbudget : c+d ≤ (m:ℝ)*(a-b*r) :=
    (div_le_iff₀ hgap).mp (hN.le.trans (by exact_mod_cast hm))
  have hmain : a*((m:ℝ)*m) ≤
      b*(complexity interpretation (single (directedHamiltonian m)) : ℝ) + c*m + d := by
    unfold a b c d
    exact_mod_cast hamiltonian_shared_complexity hk hmk
  apply (le_div_iff₀ (sq_pos_of_pos hmpos)).mpr
  apply le_of_mul_le_mul_left _ hb
  linarith only [hmain, mul_le_mul_of_nonneg_right hbudget hmpos.le,
    mul_le_mul_of_nonneg_left hm' hd]

end QGCT.Quantum
