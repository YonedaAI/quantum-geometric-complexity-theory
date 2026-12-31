module

public import QGCT.Quantum.SatTrailUniform

/-!
# A common hard threshold even for entangled recovery with arbitrary labels
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrail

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

open SatAdaptive Cslib.Quantum

variable {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]
    {ρ : BitString n → Matrix (D × Y) (D × Y) ℂ}
    {read : Pins C → BitString n → J → POVM Bool (D × Y)}

variable {i : ℕ} {d : ℝ}

lemma Good.amount (h : Good C d k i) (hf : Schedule C e (signals C) (scale i) univ F)
    (hp : Projection e) (hg : d ≤ drift (response C e)) :
    d^2*k ≤ 12 * (2*C.size+1) * scale i * (1 + uncertaintySum C e F) := by
  rw [← hf.amount]
  exact h _ (hf.test hp hg)

/-- The maximum is needed only for thresholds so high that the
estimate is vacuous. -/
def target (C : Circuit signature L 1) (d : ℝ) (k i : ℕ) :=
  max 0 (d^2*k / (12 * (2*C.size+1) * scale i) - 1)

lemma Good.target_le (h : Good C d k i) (hf : Schedule C e (signals C) (scale i) univ F)
    (hp : Projection e) (hg : d ≤ drift (response C e)) :
    target C d k i ≤ uncertaintySum C e F := by
  have hs : 0 < (scale i:ℝ) := Nat.cast_pos.mpr (scale_pos _)
  refine max_le uncertaintySum_nonneg ?_
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  exact (h.amount hf hp hg).trans_eq (by ring)

lemma Good.requests (h : Good C d k i) (hf : Schedule C e (signals C) (scale i) univ F)
    (hp : Projection e) (hg : d ≤ drift (response C e)) : target C d k i ≤ depth C F :=
  (h.target_le hf hp hg).trans uncertaintySum_le

variable [Fintype J] [DecidableEq J]

/-- The projection, mixed message, initial entanglement and readout
strategy may all be selected after seeing the threshold. -/
theorem Good.quantum (h : Good C d k i) (hf : Schedule C e (signals C) (scale i) univ F)
    (hp : Projection e) (hg : d ≤ drift (response C e))
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (hr : Private ρ σ) (hc : Responsive C e read univ F) :
    target C d k i ^ 2 ≤ depth C F *
      (18 * Real.log 2 * (entropy σ + 2*s) + 24 * failure C e σ ρ read F) :=
  (pow_le_pow_left₀ (le_max_left _ _) (h.target_le hf hp hg) 2).trans
    (hf.memory hp (scale_pos i) hρ hs hr hc)

theorem Good.reliable (h : Good C d k i) (hf : Schedule C e (signals C) (scale i) univ F)
    (hp : Projection e) (hg : d ≤ drift (response C e))
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (hr : Private ρ σ) (hc : Responsive C e read univ F)
    (hd : ReliableAlong C e σ ρ read F) :
    target C d k i ^ 2 ≤ depth C F * (18 * Real.log 2 * (entropy σ + 2*s)) :=
  (pow_le_pow_left₀ (le_max_left _ _) (h.target_le hf hp hg) 2).trans
    (hf.memory_reliable hp (scale_pos i) hρ hs hr hc hd)


end QGCT.Quantum.SatTrail
