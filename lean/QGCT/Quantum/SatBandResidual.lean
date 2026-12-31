module

public import QGCT.Quantum.SatBandDeletion

/-!
# Residual conditional cost after optimal quantum discrimination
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

open SatConditional

variable {x y : BitString n} {u : Pins C}
    {F T₁ T₂ : BitString n → Finset (Pins C)}

open SatAdaptive SatTrail SatContrast Cslib.Quantum

variable {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]
    {ρ : BitString n → Matrix (D × Y) (D × Y) ℂ}
    {read : Pins C → BitString n → J → POVM Bool (D × Y)}

variable [Fintype J] [DecidableEq J]
    {δ : ℝ} {m : Pins C → BitString n → Bool}

variable {Z N : ℝ}

/-- Retain only the excess of the conditional charge over the
trace-distance contribution of this particular request. -/
def residual (C : Circuit signature L 1) (e : BitString n → BitString L)
    (F : BitString n → Finset (Pins C)) (Z N : ℝ) (σ : BitString n → J)
    (ρ : BitString n → Matrix (D × Y) (D × Y) ℂ) (δ : ℝ) :=
  mean C F (fun w x => max 0 (δ^2 * weight C e F Z N w x -
    N * (score C e F w x * distance C e σ ρ F w x)^2))

theorem residual_bound (hf : Schedule C e R t univ F) (hp : Projection e)
    (ht : 1 ≤ t) (hN : 0 ≤ N) (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (hr : Private ρ σ) (δ : ℝ) :
    δ^2 * moving C e F Z N ≤ N * allowance σ s + residual C e F Z N σ ρ δ := by
  have h := capacity hf hp ht hρ hs hr
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ N)) _)
  rw [moving,residual,mean_mul,mean_mul,mean_add]
  exact mean_mono fun _ _ _ => sub_le_iff_le_add'.mp (le_max_right _ _)

theorem residual_omitted (h : Covers C e σ ρ F m δ) (hd : 0 ≤ δ) (hN : 0 ≤ N) (Z : ℝ) :
    residual C e F Z N σ ρ δ ≤ δ^2 * omitted C F m (weight C e F Z N) := by
  rw [omitted,mean_mul]
  refine mean_mono fun x w hw => ?_
  split
  · rename_i hm
    rw [mul_zero]
    refine max_le le_rfl (sub_nonpos.mpr ?_)
    have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd (h x w hw hm) 2)
      (mul_nonneg (by positivity : 0 ≤ N) (sq_nonneg (score C e F w x)))
    refine (mul_le_mul_of_nonneg_left ((bill_le Z hN _ score_nonneg).trans (min_le_left _ _)) (sq_nonneg _)).trans ?_
    rw [mul_pow]
    linarith only [hu]
  exact max_le (mul_nonneg (sq_nonneg _) (by
    unfold weight bill
    split
    · exact le_min (mul_nonneg hN (sq_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) score_nonneg)
    exact le_rfl))
    (sub_le_self _ (mul_nonneg (by positivity) (sq_nonneg _)))


end QGCT.Quantum.SatBand
