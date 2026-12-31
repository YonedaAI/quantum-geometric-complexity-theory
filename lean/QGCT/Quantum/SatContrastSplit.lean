module

public import QGCT.Quantum.SatContrastEntropy
public import QGCT.Quantum.SatTrailTop

/-!
# Trace distance on actual conditional histories
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatContrast

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {I : Type} {θ : BitString n → I} {h : BooleanFunction n}
    {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}

variable {P : Finset (Pins C)}
    {A B U : Finset (BitString n)} {K : Type}

variable {J : Type} {σ : BitString n → J} {t q b s r : ℕ}

open SatConditional

variable {x y : BitString n} {u : Pins C}
    {F T₁ T₂ : BitString n → Finset (Pins C)}

open SatAdaptive SatTrail Cslib.Quantum

variable {H : Type} [Fintype H] [DecidableEq H]
    {ρ : BitString n → Matrix H H ℂ} {decoder : Pins C → BitString n → POVM Bool H}

lemma gain (hρ : ∀ x, IsDensityMatrix (ρ x)) (p : BitString n → ℝ) (hd : Disjoint B U) :
    2 * energy p B * energy p U * traceDistance (blend ρ p B) (blend ρ p U) ^ 2 ≤
      (energy p B + energy p U) * Real.log 2 *
        (chi ρ p (B ∪ U) - (chi ρ p B + chi ρ p U)) := by
  rw [chi_split ρ p hd]
  have hb := energy_nonneg p B
  have hu := energy_nonneg p U
  rcases (add_nonneg hb hu).eq_or_lt with h|h
  · rw [← h,show energy p B = 0 by linarith only [h,hb,hu]]
    simp
  exact weighted_pair hb hu h (blend_density hρ _ _) (blend_density hρ _ _)
    (blend_split ρ p hd)

/-- Distinguishability of the conditional states of the receiver,
before a particular binary decoder is chosen. -/
def contrast (C : Circuit signature L 1) (e : BitString n → BitString L)
    (ρ : BitString n → Matrix H H ℂ) (p : BitString n → ℝ)
    (A : Finset (BitString n)) (w : Pins C) :=
  traceDistance (blend ρ p (side C e A w true)) (blend ρ p (side C e A w false))

theorem local_bound (C : Circuit signature L 1) (e : BitString n → BitString L)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (p : BitString n → ℝ)
    (A : Finset (BitString n)) (w : Pins C) :
    energy p A * (uncertainty C e p A w * contrast C e ρ p A w)^2 ≤ 2 * Real.log 2 *
      (chi ρ p A - (chi ρ p (side C e A w true) + chi ρ p (side C e A w false))) := by
  obtain ⟨he,hd⟩ := sides C e A w
  have h := gain hρ p hd
  rw [← energy_join p hd,he] at h
  rcases (energy_nonneg p A).eq_or_lt with hz|hz
  · have hh := hz.trans ((congrArg (energy p) he).symm.trans (energy_join p hd))
    have hb := energy_nonneg p (side C e A w true)
    have hu := energy_nonneg p (side C e A w false)
    rw [chi_zero _ hz.symm,chi_zero (A:=side C e A w true) (p:=p) ρ (by linarith only [hh,hb,hu]),
      chi_zero (A:=side C e A w false) (p:=p) ρ (by linarith only [hh,hb,hu]),← hz]
    simp
  apply le_of_mul_le_mul_left _ hz
  rw [← mul_assoc,← sq,← mul_pow,← mul_assoc,variation_eq,mul_pow,variation_sq,contrast]
  linarith only [h]


end QGCT.Quantum.SatContrast
