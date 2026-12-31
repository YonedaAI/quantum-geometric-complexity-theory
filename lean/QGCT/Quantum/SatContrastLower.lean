module

public import QGCT.Quantum.SatContrastMean

/-!
# Formula cost versus the sum of conditional variances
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

lemma uncertainty_squared (C : Circuit signature L 1) (e : BitString n → BitString L)
    (F : BitString n → Finset (Pins C)) :
    uncertaintySum C e F ^ 2 ≤ depth C F * volatility C e F := by
  rw [score_eq,depth,length_eq]
  simpa only [one_pow,one_mul,volatility,mean] using mean_sq C F (fun _ _ => 1) (score C e F)

theorem lower (hf : Schedule C e R t univ F) (hp : Projection e)
    (ht : 1 ≤ t) (hg : response C e = parity n) :
    (n:ℝ)^2 ≤ average C e F * (1 + volatility C e F) := by
  obtain ⟨W,hw,ho,hm⟩ := parity_witness hg
  have hx := hf.charge hp ht hw ho (exact_reserve C e t (ones n)) trivial
  have he := unit_pos n
  have hu := (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) he.le) hm 2).trans hx
  rw [mul_pow] at hu
  rw [average,volatility,mean,one_add_div he.ne',div_mul_div_comm,← sq,le_div_iff₀ (by positivity)]
  exact hu

theorem shared (hf : Schedule C e (signals C) t univ F) (hp : Projection e)
    (ht : 1 ≤ t) (hg : response C e = parity n) :
    (n:ℝ)^2 ≤ (cap C e univ t - depth C F * t) * (1 + volatility C e F) := by
  have hb := le_sub_iff_add_le.mpr (hf.average_shared hp ht)
  exact (lower hf hp ht hg).trans
    (mul_le_mul_of_nonneg_right hb (add_nonneg zero_le_one volatility_nonneg))

theorem good {d : ℝ} {i : ℕ} (h : Good C d k i)
    (hf : Schedule C e (signals C) (scale i) univ F)
    (hp : Projection e) (hg : d ≤ drift (response C e)) :
    target C d k i ^ 2 ≤ depth C F * volatility C e F :=
  (pow_le_pow_left₀ (le_max_left _ _) (h.target_le hf hp hg) 2).trans (uncertainty_squared C e F)


end QGCT.Quantum.SatContrast
