module

public import QGCT.Quantum.SatAdaptiveTransmission

/-!
# Readout information on a weighted binary split
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatAdaptive

open Cslib Cslib.Quantum Matrix
open QGCT.Quantum.SatNeighbor QGCT.Quantum.SatConditional
open scoped Classical BigOperators

variable {n : ℕ} {H : Type} [Fintype H] [DecidableEq H]
    {p : BitString n → ℝ} {ρ : BitString n → Matrix H H ℂ}
    {A B U : Finset (BitString n)}

theorem readout (hρ : ∀ x, IsDensityMatrix (ρ x)) (p : BitString n → ℝ)
    (hd : Disjoint B U) (M : POVM Bool H) :
    2 * energy p B * energy p U *
      (M.densityProb (blend ρ p B) true - M.densityProb (blend ρ p U) true)^2 ≤
    (energy p B + energy p U) * Real.log 2 *
      (chi ρ p (B ∪ U) - (chi ρ p B + chi ρ p U)) := by
  rw [chi_split ρ p hd]
  have hb := energy_nonneg p B
  have hu := energy_nonneg p U
  rcases (add_nonneg hb hu).eq_or_lt with h|h
  · rw [← h,show energy p B = 0 by linarith only [h,hb,hu]]
    simp
  exact mass_gain hb hu h (blend_density hρ _ _) (blend_density hρ _ _)
    (blend_split ρ p hd) M

/-- Deficits on the two children may be concentrated on arbitrary
inputs. They are charged at the node where the readout is requested. -/
lemma penalize {a b d f lo hi u v I : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hf : 0 ≤ f) (hg : lo ≤ hi)
    (ht : a * (hi-u) ≤ d) (hs : b * (v-lo) ≤ f)
    (hc : 2*a*b*(u-v)^2 ≤ (a+b)*Real.log 2*I) :
    4*a*b*(hi-lo)^2 ≤ (a+b)*(2*Real.log 2*I + 8*(hi-lo)*(d+f)) := by
  have h : a*b*((hi-lo)-(u-v)) ≤ (a+b)*(d+f) := by
    linarith only [mul_le_mul_of_nonneg_left ht hb,mul_le_mul_of_nonneg_left hs ha,
      mul_nonneg ha hd,mul_nonneg hb hf]
  linarith only [hc,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hg),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((hi-lo)-(u-v)))]


end QGCT.Quantum.SatAdaptive
