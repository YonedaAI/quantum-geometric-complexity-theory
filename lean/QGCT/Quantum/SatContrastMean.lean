module

public import QGCT.Quantum.SatContrastVariance

/-!
# Averages over requested gates, normalized per input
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

variable {f g : Pins C → BitString n → ℝ}

def mean (C : Circuit signature L 1) (F : BitString n → Finset (Pins C))
    (f : Pins C → BitString n → ℝ) :=
  levy C (ones n) f univ F / energy (ones n) univ

lemma mean_nonneg (h : ∀ w x, 0 ≤ f w x) : 0 ≤ mean C F f :=
  div_nonneg (levy_nonneg h) (unit_pos _).le

lemma mean_mono (h : ∀ x, ∀ w ∈ F x, f w x ≤ g w x) : mean C F f ≤ mean C F g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (sum_le_sum (h x)) (sq_nonneg _)) (unit_pos _).le

lemma mean_mul (C : Circuit signature L 1) (F : BitString n → Finset (Pins C))
    (c : ℝ) (f : Pins C → BitString n → ℝ) :
    c * mean C F f = mean C F (fun w x => c * f w x) := by
  simp only [mean,levy,SatTrail.ones,one_pow,one_mul,← mul_div_assoc,mul_sum]

lemma mean_add (C : Circuit signature L 1) (F : BitString n → Finset (Pins C))
    (f g : Pins C → BitString n → ℝ) :
    mean C F f + mean C F g = mean C F (fun w x => f w x + g w x) := by
  simp only [mean,levy,SatTrail.ones,one_pow,one_mul,← add_div,sum_add_distrib]

lemma mean_sq (C : Circuit signature L 1) (F : BitString n → Finset (Pins C))
    (f g : Pins C → BitString n → ℝ) :
    mean C F (fun w x => f w x * g w x) ^ 2 ≤
      mean C F (fun w x => f w x ^ 2) * mean C F (fun w x => g w x ^ 2) := by
  simp only [mean,levy,SatTrail.ones,one_pow,one_mul,div_pow,div_mul_div_comm]
  rw [← sq (energy _ _),sum_sigma',sum_sigma',sum_sigma']
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

def score (C : Circuit signature L 1) (e : BitString n → BitString L)
    (F : BitString n → Finset (Pins C)) (w : Pins C) (x : BitString n) :=
  scoreAt C e (ones n) univ (F x) x w

lemma score_nonneg : 0 ≤ score C e F w x := uncertainty_nonneg

lemma score_le : score C e F w x ≤ 1 := uncertainty_le

lemma score_eq (C : Circuit signature L 1) (e : BitString n → BitString L)
    (F : BitString n → Finset (Pins C)) :
    uncertaintySum C e F = mean C F (score C e F) := by
  simp only [uncertaintySum,tally,one_mul,mean,levy,score]

def volatility (C : Circuit signature L 1) (e : BitString n → BitString L)
    (F : BitString n → Finset (Pins C)) :=
  mean C F (fun w x => score C e F w x ^ 2)

lemma volatility_nonneg : 0 ≤ volatility C e F := mean_nonneg fun _ _ => sq_nonneg _

lemma volatility_le : volatility C e F ≤ uncertaintySum C e F := by
  rw [score_eq]
  exact mean_mono fun x w _ => pow_le_of_le_one score_nonneg score_le (by norm_num)


end QGCT.Quantum.SatContrast
