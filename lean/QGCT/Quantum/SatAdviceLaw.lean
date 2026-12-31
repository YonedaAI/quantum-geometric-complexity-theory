module

public import QGCT.Quantum.SatAdaptiveTop

/-!
# Arbitrary additional labels in weighted public cells
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatAdvice

open Cslib Cslib.Quantum Matrix
open QGCT.Quantum.SatAdaptive QGCT.Quantum.SatFlow QGCT.Quantum.SatNeighbor QGCT.Quantum.SatConditional
open scoped Classical BigOperators

variable {n : ℕ} {H : Type} [Fintype H] [DecidableEq H]
    {p : BitString n → ℝ} {ρ : BitString n → Matrix H H ℂ}
    {A B U : Finset (BitString n)}

variable {I J : Type} [Fintype I] [Fintype J]
    {θ : BitString n → I} {σ : BitString n → J}

open Cslib.Probability.PMF

def piece (σ : BitString n → J) (A : Finset (BitString n)) (j : J) :=
  A.filter fun x => σ x = j

lemma partition (p : BitString n → ℝ) (σ : BitString n → J)
    (A : Finset (BitString n)) : ∑ j, energy p (piece σ A j) = energy p A :=
  sum_fiberwise A σ _

lemma pieces_law (σ : BitString n → J) (hp : 0 < energy p A) :
    ∃ ν : PMF J, ∀ j, (ν j).toReal = (energy p A)⁻¹ * energy p (piece σ A j) := by
  let d := fun j => (energy p A)⁻¹ * energy p (piece σ A j)
  have hd (j) : 0 ≤ d j := mul_nonneg (inv_nonneg.mpr hp.le) (energy_nonneg _ _)
  have hs : ∑ j, d j = 1 := by
    unfold d
    rw [← mul_sum,partition,inv_mul_cancel₀ hp.ne']
  have he : ∑ j, ENNReal.ofReal (d j) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hd j),hs,ENNReal.ofReal_one]
  exact ⟨PMF.ofFintype _ he,fun j => ENNReal.toReal_ofReal (hd j)⟩

lemma pieces_information (p : BitString n → ℝ) (σ : BitString n → J)
    (A : Finset (BitString n)) :
    information p σ A = (energy p A * Real.log (energy p A) -
      ∑ j, energy p (piece σ A j) * Real.log (energy p (piece σ A j))) / Real.log 2 := by
  rw [information,← sum_fiberwise A σ (fun x => p x ^ 2 * Real.log (energy p (level σ A x)))]
  congr 2
  refine sum_congr rfl fun j _ => ?_
  rw [energy,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  simp only [level,(mem_filter.mp hx).2,piece,energy]

lemma local_entropy (hp : 0 < energy p A)
    {ν : PMF J} (hν : ∀ j, (ν j).toReal = (energy p A)⁻¹ * energy p (piece σ A j)) :
    information p σ A = energy p A * entropy ν := by
  rw [pieces_information,entropy_eq_sum,← mul_div_assoc,mul_sum]
  have he : energy p A * Real.log (energy p A) =
      ∑ j, energy p (piece σ A j) * Real.log (energy p A) := by rw [← sum_mul,partition]
  rw [he,← sum_sub_distrib]
  refine congrArg (· / Real.log 2) (sum_congr rfl fun j _ => ?_)
  rw [hν,Real.negMulLog]
  by_cases h : energy p (piece σ A j) = 0
  · simp [h]
  rw [Real.log_mul (inv_ne_zero hp.ne') h,Real.log_inv]
  field_simp
  ring


end QGCT.Quantum.SatAdvice
