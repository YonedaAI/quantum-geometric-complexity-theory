module

public import QGCT.Quantum.GuardHamiltonian

/-!
# Three gates per bit in the limit

Take any real coefficient below three. Fix the number of local
rounds first, then take the vertex count sufficiently large. No
circuit family, uniformity or regularity assumption is needed.
-/

@[expose] public section

noncomputable section

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Filter
open QGCT.BooleanSemantics (directedHamiltonian)

namespace QGCT.Quantum

open Guard.Chart Guard.Chart.Masks.Anchor.Cut

/-- A parameterized estimate valid once both the local tests and
the additive error fit into the specified budget. -/
theorem hamiltonian_guard_rate {m k : ℕ} (hk : 0 < k)
    (hm : 12*amount k (radius k 0)+24 ≤ m) (he : guardError k ≤ m) :
    3*k*(m*m) ≤ (k+257)*complexity interpretation (single (directedHamiltonian m)) +
      196*(m*m) := by
  have h := hamiltonian_guard_finite hk hm
  have := Nat.mul_le_mul_right m he
  omega

/-- For directed Hamiltonian cycle on the full square adjacency
matrix the minimum number of De Morgan gates per input bit is
eventually at least any prescribed real number less than three. -/
theorem hamiltonian_guard_ratio (r : ℝ) (hr : r < 3) :
    ∀ᶠ m : ℕ in atTop, r ≤
      (complexity interpretation (single (directedHamiltonian m)) : ℝ) / (m:ℝ)^2 := by
  have hd : 0 < 3-r := sub_pos.mpr hr
  obtain ⟨l,hl⟩ := exists_nat_gt ((196+257*r)/(3-r))
  let k := l+1
  have hk : 0 < k := Nat.succ_pos _
  have h : (196+257*r)/(3-r) < (k:ℝ) :=
    hl.trans_le (by exact_mod_cast Nat.le_succ l)
  have hb : ((k:ℝ)+257)*r + 196 ≤ 3*k := by
    linarith only [(div_lt_iff₀ hd).mp h]
  filter_upwards [eventually_ge_atTop (12*amount k (radius k 0)+24),
    eventually_ge_atTop (guardError k)] with m hm he
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmain : 3*(k:ℝ)*(m*m:ℝ) ≤
      ((k:ℝ)+257)*(complexity interpretation (single (directedHamiltonian m)) : ℝ) +
      196*(m*m:ℝ) := by exact_mod_cast hamiltonian_guard_rate hk hm he
  apply (le_div_iff₀ (sq_pos_of_pos hmpos)).mpr
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+257 by positivity)
  linarith only [hmain,mul_le_mul_of_nonneg_right hb (sq_nonneg (m:ℝ))]

theorem hamiltonian_guard_all_circuits (r : ℝ) (hr : r < 3) :
    ∀ᶠ m : ℕ in atTop, ∀ C : Circuit signature (m*m) 1,
      C.Computes interpretation (single (directedHamiltonian m)) →
        r ≤ (C.size:ℝ)/(m:ℝ)^2 := by
  filter_upwards [hamiltonian_guard_ratio r hr] with m hm C hc
  exact hm.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast complexity_le_of_computes C hc) (sq_nonneg _))

end QGCT.Quantum
