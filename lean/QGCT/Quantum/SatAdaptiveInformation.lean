module

public import QGCT.Quantum.SatAdaptiveBlend

/-!
# A weighted Holevo potential on arbitrary input cells
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatAdaptive

open Cslib Cslib.Quantum Matrix
open QGCT.Quantum.SatNeighbor QGCT.Quantum.SatConditional
open scoped Classical BigOperators

variable {n : ℕ} {H : Type} [Fintype H] [DecidableEq H]
    {p : BitString n → ℝ} {ρ : BitString n → Matrix H H ℂ}
    {A B U : Finset (BitString n)}

/-- Unnormalized Holevo information, in bits times the energy of
the cell. In particular empty cells cost zero. -/
def chi (ρ : BitString n → Matrix H H ℂ) (p : BitString n → ℝ)
    (A : Finset (BitString n)) :=
  energy p A * vonNeumannEntropy (blend ρ p A) -
    ∑ x ∈ A, p x ^ 2 * vonNeumannEntropy (ρ x)

lemma chi_zero (ρ : BitString n → Matrix H H ℂ) (h : energy p A = 0) : chi ρ p A = 0 := by
  rw [chi,h,zero_mul,sum_eq_zero (fun x hx => by rw [zero_at h hx,zero_mul]),sub_zero]

lemma law (hp : 0 < energy p A) :
    ∃ ν : PMF ↥A, ∀ x, (ν x).toReal = (energy p A)⁻¹ * p x.val ^ 2 := by
  let d := fun x : ↥A => (energy p A)⁻¹ * p x.val ^ 2
  have hd (x) : 0 ≤ d x := mul_nonneg (inv_nonneg.mpr hp.le) (sq_nonneg _)
  have hs : ∑ x, d x = 1 := by
    unfold d
    rw [← mul_sum,show (∑ x : ↥A, p x.val ^ 2) = energy p A from sum_attach A (fun x => p x ^ 2),
      inv_mul_cancel₀ hp.ne']
  have he : ∑ x, ENNReal.ofReal (d x) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hd x),hs,ENNReal.ofReal_one]
  exact ⟨PMF.ofFintype _ he,fun x => ENNReal.toReal_ofReal (hd x)⟩

lemma chi_ensemble (ρ : BitString n → Matrix H H ℂ) (hp : 0 < energy p A)
    {ν : PMF ↥A} (hν : ∀ x, (ν x).toReal = (energy p A)⁻¹ * p x.val ^ 2) :
    chi ρ p A = energy p A * holevoInformation ν (fun x => ρ x.val) := by
  have he : (∑ x : ↥A, (ν x).toReal • ρ x.val) = blend ρ p A := by
    simp only [hν,mul_smul,← smul_sum,blend,ite_eq_right hp.ne']
    exact congrArg ((energy p A)⁻¹ • ·) (sum_attach A (fun x => p x ^ 2 • ρ x))
  rw [chi,holevoInformation,he,mul_sub,mul_sum]
  refine congrArg (_ - ·) (Eq.trans (sum_attach A _).symm ?_)
  refine sum_congr rfl fun x _ => ?_
  simp only [hν,mul_assoc,← mul_assoc (energy p A) (energy p A)⁻¹, mul_inv_cancel₀ hp.ne',one_mul]

lemma chi_nonneg (hρ : ∀ x, IsDensityMatrix (ρ x)) (p : BitString n → ℝ)
    (A : Finset (BitString n)) : 0 ≤ chi ρ p A := by
  rcases (energy_nonneg p A).eq_or_lt with h|h
  · exact (chi_zero ρ h.symm).ge
  obtain ⟨ν,hν⟩ := law h
  rw [chi_ensemble ρ h hν]
  exact mul_nonneg h.le (holevoInformation_nonneg ν (fun _ => hρ _))

lemma chi_split (ρ : BitString n → Matrix H H ℂ) (p : BitString n → ℝ) (hd : Disjoint B U) :
    chi ρ p (B ∪ U) - (chi ρ p B + chi ρ p U) =
      (energy p B + energy p U) * vonNeumannEntropy (blend ρ p (B ∪ U)) -
        (energy p B * vonNeumannEntropy (blend ρ p B) +
          energy p U * vonNeumannEntropy (blend ρ p U)) := by
  simp only [chi,energy_join p hd,sum_union hd]
  ring


end QGCT.Quantum.SatAdaptive
