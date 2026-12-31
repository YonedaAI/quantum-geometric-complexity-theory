module

public import QGCT.Quantum.SatContrastChannel

/-!
# Independent physical readouts on truthful histories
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

def receiver (C : Circuit signature L 1) (e : BitString n → BitString L)
    (σ : BitString n → J) (ρ : BitString n → Matrix (D × Y) (D × Y) ℂ)
    (F : BitString n → Finset (Pins C)) (w : Pins C) (x : BitString n) (a : Bool) :=
  let A := history C e univ (F x) w x
  blend (SatAdvice.labeled ρ σ) (ones n) (side C e A w a)

omit [DecidableEq D] [DecidableEq Y] in
lemma receiver_density (hρ : ∀ x, IsDensityMatrix (ρ x)) (a : Bool) :
    IsDensityMatrix (receiver C e σ ρ F w x a) :=
  blend_density (SatAdvice.labeled_density hρ σ) _ _

theorem covers_iff (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    Covers C e σ ρ F m δ ↔
      ∀ x, ∀ w ∈ F x, m w x = true →
        Extracts (receiver C e σ ρ F w x true) (receiver C e σ ρ F w x false) δ := by
  unfold Covers
  refine forall_congr' fun x => forall_congr' fun w => imp_congr_right fun _ =>
    imp_congr_right fun _ => ?_
  exact (extracts_iff (receiver_density hρ _) (receiver_density hρ _)).symm

theorem Covers.sensitive {i : ℕ} {d : ℝ}
    (h : Covers C e σ ρ F m δ) (hd : 0 ≤ δ)
    (hi : Good C d k i) (hf : Schedule C e (signals C) (scale i) univ F)
    (hp : Projection e) (hg : d ≤ drift (response C e))
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (hr : Private ρ σ) :
    (δ * max 0 (target C d k i - missScore C e F m)) ^ 2 ≤
      (depth C F - missCount C F m) * allowance σ s := by
  exact (pow_le_pow_left₀ (mul_nonneg hd (le_max_left _ _))
    (mul_le_mul_of_nonneg_left (max_le (retain_nonneg _ _ _ _)
      (sub_le_sub (hi.target_le hf hp hg) le_rfl)) hd) 2).trans
    (h.sum hd hf hp (scale_pos i) hρ hs hr)


end QGCT.Quantum.SatContrast
