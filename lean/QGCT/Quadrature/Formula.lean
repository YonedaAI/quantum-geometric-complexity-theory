module

public import QGCT.Quadrature.Basis

/-!
# Unique exact formula from the traces, with arbitrary complex weights
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Quadrature

variable {I : Type*} [DecidableEq I]
open Langlands.Arithmetic

variable [Fintype I]

def parity (S A : Finset I) : ℂ := walsh (subsetBits A) S

theorem symmetric (S A : Finset I) : parity S A = parity A S := walsh_subsetBits A S

theorem orthogonal {W S T : Finset I} (hs : S ⊆ W) (ht : T ⊆ W) :
    ∑ A ∈ W.powerset, parity S A * parity T A =
      if S = T then (2 : ℂ) ^ W.card else 0 := by
  have h : (∀ i ∈ W, subsetBits S i = subsetBits T i) ↔ S = T := by
    refine ⟨fun e => ?_, fun he i _ => by rw [he]⟩
    ext i
    by_cases hi : i ∈ W
    · simpa [subsetBits] using e i hi
    · exact iff_of_false (fun h => hi (hs h)) (fun h => hi (ht h))
  have e := walsh_orthogonality (subsetBits S) (subsetBits T) W
  simp only [h] at e
  rw [← e]
  exact sum_congr rfl fun A _ => congrArg₂ (· * ·) (symmetric S A) (symmetric T A)

def moment (W : Finset I) (c : Finset I → ℂ) (A : Finset I) : ℂ :=
  ∑ S ∈ W.powerset, c S * parity S A

theorem inversion {W S : Finset I} (hs : S ⊆ W) (c : Finset I → ℂ) :
    ∑ A ∈ W.powerset, moment W c A * parity S A = c S * 2 ^ W.card := by
  simp only [moment,sum_mul,mul_assoc]
  rw [sum_comm]
  calc
    _ = ∑ T ∈ W.powerset, c T * if T = S then (2 : ℂ) ^ W.card else 0 := by
      refine sum_congr rfl fun T ht => ?_
      rw [← mul_sum,orthogonal (mem_powerset.mp ht) hs]
    _ = _ := by simp [mul_ite,hs]

theorem constant_moment {W A : Finset I} (ha : A ⊆ W) :
    moment W (fun _ => ((2 : ℂ) ^ W.card)⁻¹) A = unitMass A := by
  have e := orthogonal ha (empty_subset W)
  have he : (∑ S ∈ W.powerset, parity S A) =
      if A = ∅ then (2 : ℂ) ^ W.card else 0 := by
    rw [← e]
    exact sum_congr rfl fun S _ => by rw [symmetric S A]; simp [parity,walsh]
  rw [moment,← mul_sum,he,unitMass]
  split <;> simp

/-- Scalar trace for the given subset product. -/
def traceAt (W : Finset I) (L : List I) (S : Finset I) : ℂ :=
  expression W (parity S) L

def Exact (W : Finset I) (c : Finset I → ℂ) : Prop :=
  ∀ L : List I, L.Nodup → L.toFinset ⊆ W →
    ∑ S ∈ W.powerset, c S * traceAt W L S = if L = [] then 0 else 1

theorem exact_moment {W : Finset I} (hw : W.Nonempty)
    {c : Finset I → ℂ} (h : Exact W c) {A : Finset I} (ha : A ⊆ W) :
    moment W c A = unitMass A := by
  refine sub_eq_zero.mp (zero_of_samples hw (m := fun T => moment W c T - unitMass T) ?_ ha)
  intro L hL h'
  rw [expression_sub,exact,← h L hL h']
  exact sub_eq_zero.mpr (expression_sum W L W.powerset c parity)

/-- No sign, integrality or normalization hypothesis is needed. -/
theorem forced {W : Finset I} (hw : W.Nonempty) {c : Finset I → ℂ}
    (h : Exact W c) {S : Finset I} (hs : S ⊆ W) : c S = ((2 : ℂ) ^ W.card)⁻¹ := by
  apply mul_right_cancel₀ (pow_ne_zero W.card (by norm_num : (2 : ℂ) ≠ 0))
  rw [← inversion hs c,← inversion hs (fun _ => ((2 : ℂ) ^ W.card)⁻¹)]
  refine sum_congr rfl fun T ht => ?_
  have hh := mem_powerset.mp ht
  rw [exact_moment hw h hh,constant_moment hh]
end QGCT.Quadrature
