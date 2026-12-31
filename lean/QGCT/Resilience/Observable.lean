module

public import QGCT.Resilience.Threshold

/-!
# Product experiments and a cut defined directly by the operator family
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Resilience

open Matrix QGCT.Holography
open scoped ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
variable {A W I J E : Type*} [Fintype A] [Fintype W] [Fintype I] [Fintype E]

open Langlands.Arithmetic GeometricComplexity TensorPricing
variable [DecidableEq I]

/-- Test each square-free word on the logical system against its own
boundary representative. The order is irrelevant for commuting families. -/
def experiment (V : E → Matrix A I ℂ) (M : J → Matrix I I ℂ)
    (U : Finset J) (B : Finset J → Matrix A A ℂ) :=
  (∑ S ∈ U.powerset,
    energy (cut (fun e => V e * wordOperator M S.toList) - B S * cut V)) / (2:ℝ)^U.card

omit [Fintype A] [Fintype E] in
theorem target_word (V : E → Matrix A I ℂ) (F : J → I → Bool) (S : Finset J) :
    cut (fun e => V e * wordOperator (fun j => Phase.matrix (F j)) S.toList) =
    target V F S := by
  have hh := parityProbe_word (fun i j => F j i) S.toList S.nodup_toList
  rw [Finset.toList_toFinset] at hh
  simp only [←hh]
  ext a ⟨e,i⟩
  simp only [cut,of_apply,Phase.matrix,mul_diagonal,target]
  rw [mul_comm]
  exact congrArg (· * V e a i) (phaseSign_parityProbe (fun i j => F j i) S i)

theorem experiment_eq (V : E → Matrix A I ℂ) (F : J → I → Bool) (U : Finset J) :
    experiment V (fun j => Phase.matrix (F j)) U = loss V F U := by
  funext B
  simp only [experiment,target_word,loss]

variable {D : Type*} [PseudoMetricSpace D]
/-- The set ranges over all code shapes, linear responses and networks. -/
def budget (x y : D) (M : J → Matrix I I ℂ) (U : Finset J) (ε : ℝ) : Set ℝ :=
  {q | ∃ (A E : Type) (_ : Fintype A) (_ : Fintype E) (V : E → Matrix A I ℂ)
    (B : Finset J → Matrix A A ℂ), Encodes V ∧
      experiment V M U B ≤ ε * Fintype.card I ∧ q ∈ networkPrices x y (cut V)}
end QGCT.Resilience
