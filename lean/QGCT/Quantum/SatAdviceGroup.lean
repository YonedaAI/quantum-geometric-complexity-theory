module

public import QGCT.Quantum.SatAdviceLaw

/-!
# Charging arbitrary quantum information revealed by a label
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

omit [DecidableEq H] [Fintype H] in
lemma label_blend (ρ : BitString n → Matrix H H ℂ) (hp : 0 < energy p A)
    {ν : PMF J} (hν : ∀ j, (ν j).toReal = (energy p A)⁻¹ * energy p (piece σ A j)) :
    (∑ j, (ν j).toReal • blend ρ p (piece σ A j)) = blend ρ p A := by
  simp only [hν,mul_smul,scaled_blend,← smul_sum]
  rw [blend,ite_eq_right hp.ne']
  exact congrArg ((energy p A)⁻¹ • ·) (sum_fiberwise A σ (fun x => p x ^ 2 • ρ x))

theorem label_gain (ρ : BitString n → Matrix H H ℂ) (hp : 0 < energy p A)
    {ν : PMF J} (hν : ∀ j, (ν j).toReal = (energy p A)⁻¹ * energy p (piece σ A j)) :
    chi ρ p A - (∑ j, chi ρ p (piece σ A j)) =
      energy p A * holevoInformation ν (fun j => blend ρ p (piece σ A j)) := by
  rw [holevoInformation,label_blend ρ hp hν,mul_sub,mul_sum]
  have hs : (∑ j, energy p A * ((ν j).toReal * vonNeumannEntropy (blend ρ p (piece σ A j)))) =
      ∑ j, energy p (piece σ A j) * vonNeumannEntropy (blend ρ p (piece σ A j)) := by
    refine sum_congr rfl fun j _ => ?_
    rw [hν,← mul_assoc,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  rw [hs]
  simp only [chi,sum_sub_distrib]
  rw [show (∑ j, ∑ x ∈ piece σ A j, p x ^ 2 * vonNeumannEntropy (ρ x)) =
    ∑ x ∈ A, p x ^ 2 * vonNeumannEntropy (ρ x) from sum_fiberwise A σ _]
  ring

/-- Conditioning on a label can cost at most its entropy in bits.
All quantum states may be mixed. -/
theorem chi_piece (hρ : ∀ x, IsDensityMatrix (ρ x)) (p : BitString n → ℝ)
    (σ : BitString n → J) (A : Finset (BitString n)) :
    chi ρ p A ≤ information p σ A + ∑ j, chi ρ p (piece σ A j) := by
  rcases (energy_nonneg p A).eq_or_lt with h|h
  · rw [chi_zero ρ h.symm]
    exact add_nonneg (information_nonneg _ _ _) (sum_nonneg fun _ _ => chi_nonneg hρ _ _)
  obtain ⟨ν,hν⟩ := pieces_law σ h
  rw [← sub_le_iff_le_add,label_gain ρ h hν,local_entropy h hν]
  exact mul_le_mul_of_nonneg_left (holevoInformation_le_entropy _
    (fun j => blend_density hρ p (piece σ A j))) h.le

theorem conditioned (hρ : ∀ x, IsDensityMatrix (ρ x)) (p : BitString n → ℝ)
    (θ : BitString n → I) (σ : BitString n → J) :
    knowledge ρ p θ ≤ fresh p σ θ + knowledge ρ p (fun x => (θ x,σ x)) := by
  have he (i j) : block (fun x => (θ x,σ x)) (i,j) = piece σ (block θ i) j := by
    ext x
    simp [piece,mem_block]
  rw [knowledge,fresh,knowledge,← add_div,Fintype.sum_prod_type]
  simp only [he,← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => chi_piece hρ p σ _) (energy_nonneg p _)


end QGCT.Quantum.SatAdvice
