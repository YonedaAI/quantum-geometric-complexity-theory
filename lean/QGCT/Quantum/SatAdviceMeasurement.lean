module

public import QGCT.Quantum.SatAdviceLabel
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder

/-!
# Selecting a joint measurement from the hidden label
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatAdvice

open Cslib Cslib.Quantum Matrix
open QGCT.Quantum.SatAdaptive QGCT.Quantum.SatNeighbor QGCT.Quantum.SatConditional
open scoped Classical BigOperators ComplexOrder

variable {n s : ℕ} {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]
    {p : BitString n → ℝ} {ρ : BitString n → Matrix (D × Y) (D × Y) ℂ}
    {A : Finset (BitString n)}

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {θ : BitString n → I} {σ : BitString n → J}

def choose (M : J → POVM Bool (D × Y)) : POVM Bool (D × Y × J) where
  effect b := arrange (blockDiagonal fun j => (M j).effect b)
  posSemidef b := (posSemidef_blockDiagonal fun j => (M j).posSemidef b).submatrix _
  sum_effect := by
    have he : (fun j => (M j).effect true) + (fun j => (M j).effect false) = 1 := by
      funext j
      exact (Fintype.sum_bool _).symm.trans (M j).sum_effect
    have hadd (N U : Matrix ((D × Y) × J) ((D × Y) × J) ℂ) :
        arrange N + arrange U = arrange (N+U) := rfl
    rw [Fintype.sum_bool,hadd,← blockDiagonal_add,he,blockDiagonal_one,arrange,
      submatrix_one_equiv]

lemma choose_prob (M : J → POVM Bool (D × Y)) (ρ : BitString n → Matrix (D × Y) (D × Y) ℂ)
    (σ : BitString n → J) (x : BitString n) (b : Bool) :
    (choose M).densityProb (labeled ρ σ x) b = (M (σ x)).densityProb (ρ x) b := by
  have h (N U : Matrix ((D × Y) × J) ((D × Y) × J) ℂ) :
      (arrange N * arrange U).trace = (N * U).trace :=
    (congrArg Matrix.trace (submatrix_mul_equiv N U _
      (Equiv.prodAssoc D Y J).symm _)).trans (trace_arrange _)
  unfold POVM.densityProb
  simp only [choose,labeled,h,classicalQuantumState,← blockDiagonal_mul,trace_blockDiagonal]
  congr 1
  rw [sum_eq_single (σ x)]
  · simp [PMF.pure_apply]
  · intro j _ hj
    simp [PMF.pure_apply,hj]
  · simp


end QGCT.Quantum.SatAdvice
