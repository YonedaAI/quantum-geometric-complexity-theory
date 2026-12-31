module

public import QGCT.Quantum.SatTrailLabels

/-!
# Demand for novel high-cost shared values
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

def ReliableAlong (C : Circuit signature L 1) (e : BitString n → BitString L)
    (σ : BitString n → J) (ρ : BitString n → Matrix (D × Y) (D × Y) ℂ)
    (read : Pins C → BitString n → J → POVM Bool (D × Y))
    (F : BitString n → Finset (Pins C)) :=
  ∀ x, ∀ w ∈ F x, if observe C e w x then
    2/3 ≤ (read w x (σ x)).densityProb (ρ x) true
    else (read w x (σ x)).densityProb (ρ x) true ≤ 1/3

lemma ReliableAlong.zero (hc : ReliableAlong C e σ ρ read F) :
    failure C e σ ρ read F = 0 := by
  unfold failure missed levy
  apply div_eq_zero_iff.mpr
  left
  refine sum_eq_zero fun x _ => mul_eq_zero.mpr (Or.inr (sum_eq_zero fun w hw => ?_))
  have h := hc x w hw
  unfold deficit
  apply max_eq_left
  split at h <;> simp only [*,ite_true,ite_false,Bool.false_eq_true] <;> linarith

theorem Schedule.hard_shared (hf : Schedule C e (signals C) t univ F)
    (hp : Projection e) (ht : 1 ≤ t) (hg : response C e = parity n) :
    (n:ℝ)^2 ≤ (cap C e univ t - depth C F * t) * (1 + depth C F) := by
  have hb := le_sub_iff_add_le.mpr (hf.average_shared hp ht)
  exact (hf.parity_cost hp ht hg).trans
    (mul_le_mul_of_nonneg_right hb (add_nonneg zero_le_one depth_nonneg))

theorem Schedule.hard_all (hf : Schedule C e univ t univ F)
    (hp : Projection e) (ht : 1 ≤ t) (hg : response C e = parity n) :
    (n:ℝ)^2 ≤ (1 + 2 * depth C F) * t * (1 + depth C F) :=
  (hf.parity_cost hp ht hg).trans (mul_le_mul_of_nonneg_right
    (hf.average_all hp ht) (add_nonneg zero_le_one depth_nonneg))

variable [Fintype J] [DecidableEq J]

theorem Schedule.reliable (hf : Schedule C e (signals C) t univ F)
    (hp : Projection e) (ht : 1 ≤ t) (hg : response C e = parity n)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (hr : Private ρ σ) (hc : Responsive C e read univ F)
    (hd : ReliableAlong C e σ ρ read F) :
    (n:ℝ)^2 ≤ (cap C e univ t - depth C F * t) *
      (1 + 18 * Real.log 2 * (entropy σ + 2*s)) := by
  have hb := le_sub_iff_add_le.mpr (hf.average_shared hp ht)
  have hi := hf.advice hp ht hg hρ hs hr hc
  rw [hd.zero,mul_zero,add_zero] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right hb
    (add_nonneg zero_le_one (mul_nonneg (by positivity)
      (add_nonneg (entropy_nonneg _) (by positivity)))))


end QGCT.Quantum.SatTrail
