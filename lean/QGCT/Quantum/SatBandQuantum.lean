module

public import QGCT.Quantum.SatBandResidual

/-!
# Unresolved conditional cost even after arbitrary quantum coverage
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

variable {d Z N : ℝ}

theorem continuous (hf : Schedule C e (signals C) (threshold Z) univ F)
    (hp : Projection e) (hc : Calibrated C d N Z) (hN : 0 < N)
    (hd : d ≤ drift (response C e))
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (hr : Private ρ σ) (δ : ℝ) :
    δ^2 * (3*d*Z) ≤ 4 * (N * (δ^2 + allowance σ s) + residual C e F Z N σ ρ δ) := by
  have hx := mul_le_mul_of_nonneg_left (demand hf hp hc hN hd) (sq_nonneg δ)
  have hy := residual_bound (Z:=Z) hf hp (threshold_pos hc.1) hN.le hρ hs hr δ
  linarith only [hx,hy]

theorem deletion (hf : Schedule C e (signals C) (threshold Z) univ F)
    (hp : Projection e) (hc : Calibrated C d N Z) (hN : 0 < N)
    (hd : d ≤ drift (response C e))
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (hr : Private ρ σ) (h : Covers C e σ ρ F m δ) (hδ : 0 ≤ δ) (P : Finset (Pins C)) :
    δ^2 * (3*d*Z) ≤
      4 * (N * (δ^2 * (P.card+1) + allowance σ s) + δ^2 * unseen C e F Z N m P) := by
  have hx := continuous hf hp hc hN hd hρ hs hr δ
  have hy := (residual_omitted h hδ hN.le Z).trans
    (mul_le_mul_of_nonneg_left (erased hf hN.le m P) (sq_nonneg δ))
  linarith only [hx,hy]

/-- A short common encoding leaves a large bill, even allowing free
omissions and different optimal channels at each history. -/
theorem unresolved (hf : Schedule C e (signals C) (threshold Z) univ F)
    (hp : Projection e) (hc : Calibrated C d N Z) (hN : 0 < N)
    (hd : d ≤ drift (response C e)) (h₀ : 0 ≤ d)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (hr : Private ρ σ) (h : Covers C e σ ρ F m δ) (hδ : 0 < δ) (P : Finset (Pins C)) :
    27 * d^4 * N ≤ 64 * (2*C.size+1:ℝ) *
      (N * (P.card + 1 + allowance σ s / δ^2) + unseen C e F Z N m P)^3 := by
  have hx := deletion hf hp hc hN hd hρ hs hr h hδ.le P
  refine cube hc h₀ (le_of_mul_le_mul_left ?_ (by positivity : 0 < δ^2))
  refine hx.trans_eq ?_
  field_simp


end QGCT.Quantum.SatBand
