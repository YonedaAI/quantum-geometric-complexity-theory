module

public import QGCT.Quantum.SatCorrelationTop

/-!
# Real masses at a binary split in a weighted adversary
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatConditional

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
    {A B U : Finset (BitString n)} {K : Type} {ρ : BitString n → K}
open Real

/-- Unnormalized binary information in bits, including zero masses. -/
def binary (a b : ℝ) :=
  ((a+b) * log (a+b) - a * log a - b * log b) / log 2

variable {a b : ℝ}

lemma binary_eq (ha : 0 ≤ a) (hb : 0 ≤ b) :
    binary a b = (a+b) * binEntropy (a/(a+b)) / log 2 := by
  rcases ha.eq_or_lt with e|ha
  · simp [binary,← e]
  rcases hb.eq_or_lt with e|hb
  · simp [binary,← e,ha.ne']
  have he : 1 - a/(a+b) = b/(a+b) := by field_simp;ring
  rw [binary,binEntropy_eq_negMulLog_add_negMulLog_one_sub,he]
  simp only [negMulLog_def]
  rw [log_div ha.ne' (by positivity),log_div hb.ne' (by positivity)]
  field_simp
  ring

lemma binary_lower (ha : 0 ≤ a) (hb : 0 ≤ b) :
    4*a*b ≤ (a+b)*binary a b := by
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have h₀ : a = 0 := by linarith
    have h₁ : b = 0 := by linarith
    simp [h₀,h₁]
  have he := variance_le_entropy (p:=a/(a+b)) (div_nonneg ha h.le)
    ((div_le_one h).mpr (le_add_of_nonneg_right hb))
  rw [binary_eq ha hb,← mul_div_assoc,le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  have hh := mul_le_mul_of_nonneg_left he (sq_nonneg (a+b))
  refine le_trans (le_of_eq ?_) (hh.trans_eq (by ring))
  field_simp
  ring

lemma binary_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ binary a b := by
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have h₀ : a = 0 := by linarith
    have h₁ : b = 0 := by linarith
    simp [binary,h₀,h₁]
  apply le_of_mul_le_mul_left _ h
  rw [mul_zero]
  exact (show 0 ≤ 4*a*b by positivity).trans (binary_lower ha hb)

lemma binary_upper (ha : 0 ≤ a) (hb : 0 ≤ b) :
    binary a b ≤ a+b := by
  rw [binary_eq ha hb,div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  exact mul_le_mul_of_nonneg_left binEntropy_le_log_two (add_nonneg ha hb)

end QGCT.Quantum.SatConditional
