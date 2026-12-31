module

public import QGCT.Masking.QueryCycleThreshold

/-!
# Exponential precision after normalization by the representation dimension

For the c-th power the geometric base is 2^((c+1)/2). The cutoff
holds on both sides for every positive c and includes the endpoint
for odd c. The higher-order endpoint theorem holds for every c.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Cycles

open Magnitude

variable {U : ℕ → Set ℕ} {n c : ℕ} {b : ℝ}

def Normalized (U : ℕ → Set ℕ) (c : ℕ) (b : ℝ) : Tests := fun n f g =>
  ∀ m ∈ U n, ∀ xs : Fin m → BitString n,
    |moment f xs^c - moment g xs^c| / (2^n)^c ≤ 1/b^n

theorem normalize (n c : ℕ) (b t : ℝ) :
    t / (2^n)^c ≤ 1/b^n ↔ t ≤ (2^c / b)^n := by
  rw [div_le_iff₀ (by positivity),div_pow,one_div,inv_mul_eq_div,← pow_mul,← pow_mul,mul_comm n c]

theorem normalized_eq (U : ℕ → Set ℕ) (c : ℕ) (b : ℝ) :
    Normalized U c b = Accept U c (2^c/b) := by
  funext n f g
  simp only [Normalized,Accept,Close,normalize]

theorem factor (hc : 0 < c) : ((2:ℝ)^c)^2 = 2^(c-1)*2^(c+1) := by
  rw [← pow_add,← pow_mul,show c*2 = c-1+(c+1) by omega]

theorem le_iff (hc : 0 < c) (hb : 0 < b) :
    (2^c/b)^2 ≤ 2^(c-1) ↔ 2^(c+1) ≤ b^2 := by
  rw [div_pow,div_le_iff₀ (by positivity),factor hc,mul_le_mul_iff_of_pos_left (by positivity)]

theorem lt_iff (hc : 0 < c) (hb : 0 < b) :
    (2^c/b)^2 < 2^(c-1) ↔ 2^(c+1) < b^2 := by
  rw [div_pow,div_lt_iff₀ (by positivity),factor hc,mul_lt_mul_iff_of_pos_left (by positivity)]

theorem precision (hc : 0 < c) (hb : 0 < b) (hu : Envelope U)
    (he : Odd c ∨ b^2 ≠ 2^(c+1)) :
    let ok := Enough U ∧ 2^(c+1) ≤ b^2
    (Magnitude.Preserves (Normalized U c b) size ↔ ok) ∧
    (Magnitude.Preserves (Normalized U c b) batchSize ↔ ok) := by
  have he' : Odd c ∨ (2^c/b)^2 ≠ 2^(c-1) := by
    apply he.imp_right
    intro hn he
    exact hn (le_antisymm (le_of_not_gt fun h => he.not_lt ((lt_iff hc hb).mpr h))
      ((le_iff hc hb).mp he.le))
  rw [normalized_eq]
  simpa only [le_iff hc hb] using classify hc (by positivity : 0 < 2^c/b) hu he'

theorem precision_required (hc : 0 < c) (hb : 0 < b) (hu : Envelope U)
    (h : Magnitude.Preserves (Normalized U c b) size ∨
      Magnitude.Preserves (Normalized U c b) batchSize) :
    Enough U ∧ 2^(c+1) ≤ b^2 := by
  rw [normalized_eq] at h
  simpa only [le_iff hc hb] using required hc (by positivity : 0 < 2^c/b) hu h

theorem precision_endpoint (hc : 0 < c) (hb : 0 < b) (he : 2^(c+1) ≤ b^2)
    {r : ℕ → ℕ} (hr : Scale r)
    (hu : ∀ᶠ n in atTop, ∃ t ≥ (n+1)*r n, 2*t ∈ U n) :
    Both (Normalized U c b) := by
  rw [normalized_eq]
  exact endpoint hc ((le_iff hc hb).mpr he) hr hu

end Coherent.Cycles

end QGCT.Masking
