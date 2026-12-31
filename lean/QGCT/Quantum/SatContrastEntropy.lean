module

public import QGCT.Quantum.SatAdaptiveBinary

/-!
# The full trace distance is paid by binary Holevo information
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatContrast

open Cslib Cslib.Quantum Matrix
open SatAdaptive
open scoped Classical BigOperators

variable {H : Type} [Fintype H] [DecidableEq H]
    {ρ σ τ : Matrix H H ℂ} {Y : Type} [Fintype Y] [DecidableEq Y]

open Cslib.ForMathlib.WithTop (mul_le_mul_of_nonneg_coe_left)

lemma pinsker (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    ((2 * traceDistance ρ σ ^ 2 : ℝ) : WithTop ℝ) ≤ relativeEntropy ρ σ := by
  refine le_trans (WithTop.coe_le_coe.mpr ?_) (traceNorm_sub_sq_div_two_le_relativeEntropy hρ hσ)
  rw [traceDistance]
  exact le_of_eq (by ring)

theorem ensemble (p : PMF Y) {w : Y → Matrix H H ℂ}
    (h : ∀ y, IsDensityMatrix (w y)) :
    (∑ y, (p y).toReal * (2 * traceDistance (w y) (∑ i, (p i).toReal • w i) ^ 2)) ≤
      Real.log 2 * holevoInformation p w := by
  have hm := (isDensityMatrix_classicalQuantumState p h).partialTraceRight
  rw [partialTraceRight_classicalQuantumState] at hm
  rw [← WithTop.coe_le_coe,← mutualInformation_classicalQuantumState_eq_holevoInformation p h,
    mutualInformation_classicalQuantumState p h,partialTraceRight_classicalQuantumState,WithTop.coe_sum]
  refine sum_le_sum fun y _ => ?_
  rw [WithTop.coe_mul]
  exact mul_le_mul_of_nonneg_coe_left ENNReal.toReal_nonneg (pinsker (h y) hm)

theorem pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    2*a*b*traceDistance ρ σ ^ 2 ≤ Real.log 2 *
      (vonNeumannEntropy (a • ρ + b • σ) -
        (a * vonNeumannEntropy ρ + b * vonNeumannEntropy σ)) := by
  obtain ⟨p,h₁,h₂⟩ := two_point ha hb h
  let w := fun i : Bool => if i then ρ else σ
  let T := a • ρ + b • σ
  have hw : ∀ i, IsDensityMatrix (w i) := by rintro (_|_) <;> assumption
  have ht := ensemble p hw
  simp only [holevoInformation,Fintype.sum_bool,h₁,h₂,w,Bool.false_eq_true,ite_true,ite_false]
    at ht
  have hu := traceDistance_triangle ρ T σ
  rw [traceDistance_comm T σ] at hu
  have hv := binary_variance h (traceDistance ρ T) (-traceDistance σ T) 0
  rw [sub_neg_eq_add,sub_zero,sub_zero,neg_sq] at hv
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (traceDistance_nonneg _ _) hu 2)
    (by positivity)).trans (hv.trans ht)


lemma weighted_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a+b)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (he : (a+b) • τ = a • ρ + b • σ) :
    2*a*b*traceDistance ρ σ ^ 2 ≤ (a+b)*Real.log 2 *
      ((a+b) * vonNeumannEntropy τ -
        (a * vonNeumannEntropy ρ + b * vonNeumannEntropy σ)) := by
  have hx := pair (div_nonneg ha h.le) (div_nonneg hb h.le)
    (by rw [← add_div,div_self h.ne']) hρ hσ
  have hv : (a/(a+b)) • ρ + (b/(a+b)) • σ = τ := by
    rw [div_eq_inv_mul,div_eq_inv_mul,mul_smul,mul_smul,← smul_add,← he,
      inv_smul_smul₀ h.ne']
  rw [hv] at hx
  have hw := mul_le_mul_of_nonneg_left hx (sq_nonneg (a+b))
  field_simp at hw
  linarith only [hw]

end QGCT.Quantum.SatContrast
