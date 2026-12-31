module

public import QGCT.Quantum.SatContrastMask

/-!
# Partial distinguishability with all earlier true replies supplied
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

variable {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]
    {ρ : BitString n → Matrix (D × Y) (D × Y) ℂ}
    {read : Pins C → BitString n → J → POVM Bool (D × Y)}

variable [Fintype J] [DecidableEq J]
    {δ : ℝ} {m : Pins C → BitString n → Bool}

/-- Requests may be retained in hindsight, after seeing the input.
Their trace distances are computed on the full true histories, without
excluding inputs on which a request was dropped. -/
def Covers (C : Circuit signature L 1) (e : BitString n → BitString L)
    (σ : BitString n → J) (ρ : BitString n → Matrix (D × Y) (D × Y) ℂ)
    (F : BitString n → Finset (Pins C)) (m : Pins C → BitString n → Bool) (δ : ℝ) :=
  ∀ x, ∀ w ∈ F x, m w x = true → δ ≤ distance C e σ ρ F w x

theorem Covers.energy (h : Covers C e σ ρ F m δ) (hd : 0 ≤ δ)
    (hf : Schedule C e R t univ F) (hp : Projection e)
    (ht : 1 ≤ t) (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (hr : Private ρ σ) :
    δ^2 * volatility C e F ≤ allowance σ s + δ^2 * missSquare C e F m := by
  refine le_trans ?_ (add_le_add_left (capacity hf hp ht hρ hs hr) _)
  rw [volatility,missSquare,omitted,mean_mul,mean_mul,mean_add]
  refine mean_mono fun x w hw => ?_
  rw [mul_pow]
  split
  · rename_i he
    rw [mul_zero,add_zero,mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd (h x w hw he) 2) (sq_nonneg _)
  exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem Covers.sum (h : Covers C e σ ρ F m δ) (hd : 0 ≤ δ)
    (hf : Schedule C e R t univ F) (hp : Projection e)
    (ht : 1 ≤ t) (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (hr : Private ρ σ) :
    (δ * (uncertaintySum C e F - missScore C e F m)) ^ 2 ≤
      (depth C F - missCount C F m) * allowance σ s := by
  rw [retain_count]
  refine le_trans ?_ (weighted hf hp ht hρ hs hr (retain m))
  refine pow_le_pow_left₀ (mul_nonneg hd (retain_nonneg _ _ _ _)) ?_ 2
  rw [retain_score,mean_mul]
  refine mean_mono fun x w hw => ?_
  cases he : m w x with
  | false => simp [retain,he]
  | true =>
    simp only [retain,he,ite_true,one_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (h x w hw he) score_nonneg


end QGCT.Quantum.SatContrast
