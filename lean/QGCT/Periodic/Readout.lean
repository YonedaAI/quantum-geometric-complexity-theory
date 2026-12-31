module

public import QGCT.Periodic.Scaling

/-!
# An exact arithmetic readout of each finite frequency prefix
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Periodic


open Matrix FiniteField QGCT.Langlands.Arithmetic QGCT.Comparison QGCT.Spectral
open scoped PowerSeries.WithPiTopology

variable {M : ℕ} (z : Fin M → ℕ) (L : ℕ)

def multiplier (d : ℕ) : ℝ := 2^M * (scale z : ℝ)^d

theorem positive (d : ℕ) : 0 < multiplier z d := by
  have := scale_pos z
  unfold multiplier
  positivity

theorem scaled (d : ℕ) :
    ∑ a, (alph z a : ℂ)^d = ((multiplier z d * observation z d : ℝ) : ℂ) := by
  have h := congrArg Complex.ofReal (scale_sum z d)
  unfold multiplier
  push_cast at h ⊢
  exact h

theorem arithmetic {d : ℕ} (hd : 0 < d) (hl : d ≤ L) :
    (operator (alph z) L ^ d).val.trace =
      ((multiplier z d * observation z d : ℝ) : ℂ) := by
  rw [power_trace _ L hd hl,scaled]

variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

def reading (d : ℕ) :=
  (representation (alph z) L k p (frob k p (period L) ^ d)).val.trace.re /
    multiplier z d

theorem reading_eq {d : ℕ} (hd : 0 < d) (hl : d ≤ L) :
    reading z L k p d = observation z d := by
  rw [reading,map_pow,frobenius,arithmetic _ _ hd hl,Complex.ofReal_re,
    mul_div_cancel_left₀ _ (positive _ _).ne']

theorem place_eq (P : Place k) (hl : degree P ≤ L) :
    (representation (alph z) L k p (localFrob k p (period L) P)).val.trace =
      ((multiplier z (degree P) * observation z (degree P) : ℝ) : ℂ) := by
  rw [local_trace _ _ _ _ P hl,scaled]

theorem agreement (s : Bool) (i M : ℕ) {d : ℕ} (hd : 0 < d) (hl : d ≤ L) :
    reading (levels s i M) L k p d = moment (cut M) (sample s i) d := by
  rw [reading_eq _ _ _ _ hd hl,observation_eq]

theorem accuracy (s : Bool) (i M : ℕ) {d : ℕ} (hd : 0 < d) (hl : d ≤ L) :
    moment mass (sample s i) d - reading (levels s i M) L k p d ∈
      Set.Icc 0 ((1/2:ℝ)^M) := by
  rw [agreement _ _ _ _ _ _ hd hl]
  exact (data s i).error M d

end QGCT.Periodic
