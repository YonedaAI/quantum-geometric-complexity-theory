module

public import QGCT.Quantum.SatContrastTop

/-!
# Two local bounds for a requested conditional formula
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatBand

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

open SatConditional SatTrail SatContrast

variable {x y : BitString n} {u : Pins C}
    {F T₁ T₂ : BitString n → Finset (Pins C)}

variable {z a : ℕ}


def localPrice (v : ℝ) (c : ℕ) (u : ℝ) :=
  max 0 (2*v * Real.sqrt c * u - c)

lemma cost_plus (v : ℝ) (c : ℕ) (u : ℝ) :
    2*v * Real.sqrt c * u ≤ c + localPrice v c u :=
  sub_le_iff_le_add'.mp (le_max_right _ _)

/-- The first bound saturates even for very expensive replies.
The second costs only the square root of the minimum formula size. -/
lemma localPrice_le {v u : ℝ} (hv : 0 ≤ v) (hu : 0 ≤ u) (c : ℕ) :
    localPrice v c u ≤ min (v^2 * u^2) (2*v * Real.sqrt c * u) := by
  refine max_le (le_min (by positivity) (by positivity)) (le_min ?_ ?_)
  · linarith only [sq_nonneg (Real.sqrt c - v*u),Real.sq_sqrt (Nat.cast_nonneg c)]
  exact sub_le_self _ (Nat.cast_nonneg _)

lemma separate (hw : Witness W p) (hp : Projection e) (A : Finset (BitString n)) (w : Pins C) :
    2 * rectangle W (side C e A w true) (side C e A w false) ≤
      Real.sqrt (least C e w A) * SatTrail.variation C e p A w := by
  have hc : Certified W p (side C e A w true) (side C e A w false) (least C e w A) :=
    split_gate hw hp w
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) variation_nonneg)
  rw [mul_pow (Real.sqrt _),Real.sq_sqrt (Nat.cast_nonneg _),variation_sq]
  unfold Certified at hc
  linarith only [hc]

lemma split_price {v : ℝ} (hv : 0 ≤ v) (hw : Witness W p) (hp : Projection e)
    (A : Finset (BitString n)) (w : Pins C) :
    2*v * (2 * rectangle W (side C e A w true) (side C e A w false)) ≤
      least C e w A * energy p A +
        energy p A * localPrice v (least C e w A) (uncertainty C e p A w) := by
  have hh := mul_le_mul_of_nonneg_left (separate hw hp A w)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hv)
  rw [← variation_eq] at hh
  have hp := mul_le_mul_of_nonneg_left
    (cost_plus v (least C e w A) (uncertainty C e p A w)) (energy_nonneg p A)
  linarith only [hh,hp]


end QGCT.Quantum.SatBand
