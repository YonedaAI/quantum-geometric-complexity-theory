module

public import QGCT.Quantum.SatAdaptiveVariation

/-!
# Information gain at a binary quantum readout
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatAdaptive

open Cslib Cslib.Quantum Matrix
open scoped Classical BigOperators

variable {H : Type} [Fintype H] [DecidableEq H]
    {ρ σ τ : Matrix H H ℂ} {Y : Type} [Fintype Y]

lemma binary_variance {a b : ℝ} (h : a+b = 1) (u v z : ℝ) :
    2*a*b*(u-v)^2 ≤ a*(2*(u-z)^2) + b*(2*(v-z)^2) := by
  rw [show a = 1-b by linarith]
  nlinarith only [sq_nonneg ((1-b)*u+b*v-z)]

lemma two_point {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1) :
    ∃ p : PMF Bool, (p true).toReal = a ∧ (p false).toReal = b := by
  let d := fun i : Bool => ENNReal.ofReal (if i then a else b)
  have hd : ∑ i, d i = 1 := by
    rw [Fintype.sum_bool]
    change ENNReal.ofReal a + ENNReal.ofReal b = 1
    rw [← ENNReal.ofReal_add ha hb,h,ENNReal.ofReal_one]
  exact ⟨PMF.ofFintype d hd,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb⟩

theorem binary_gain {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (M : POVM Bool H) :
    2*a*b*(M.densityProb ρ true - M.densityProb σ true)^2 ≤ Real.log 2 *
      (vonNeumannEntropy (a • ρ + b • σ) -
        (a * vonNeumannEntropy ρ + b * vonNeumannEntropy σ)) := by
  obtain ⟨p,h₁,h₂⟩ := two_point ha hb h
  let w := fun i : Bool => if i then ρ else σ
  have hw : ∀ i, IsDensityMatrix (w i) := by rintro (_|_) <;> assumption
  have ht := variation p hw M
  simp only [holevoInformation,Fintype.sum_bool,h₁,h₂,w,Bool.false_eq_true,ite_true,ite_false]
    at ht
  exact (binary_variance h _ _ _).trans ht

/-- Unnormalized form needed for a tree whose cells have arbitrary
weights. The two incoming states can be mixed states. -/
lemma mass_gain {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a+b)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (he : (a+b) • τ = a • ρ + b • σ) (M : POVM Bool H) :
    2*a*b*(M.densityProb ρ true - M.densityProb σ true)^2 ≤ (a+b)*Real.log 2 *
      ((a+b) * vonNeumannEntropy τ -
        (a * vonNeumannEntropy ρ + b * vonNeumannEntropy σ)) := by
  have hx := binary_gain (div_nonneg ha h.le) (div_nonneg hb h.le)
    (by rw [← add_div,div_self h.ne']) hρ hσ M
  have hv : (a/(a+b)) • ρ + (b/(a+b)) • σ = τ := by
    rw [div_eq_inv_mul,div_eq_inv_mul,mul_smul,mul_smul,← smul_add,← he,
      inv_smul_smul₀ h.ne']
  rw [hv] at hx
  have hw := mul_le_mul_of_nonneg_left hx (sq_nonneg (a+b))
  field_simp at hw
  linarith only [hw]


end QGCT.Quantum.SatAdaptive
