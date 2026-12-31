module

public import QGCT.Quantum.Copies
public import CslibFrontier.Foundations.Quantum.POVM
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Connecting binary tests to CSLib measurements

A finite joint POVM followed by any randomized binary decision rule induces
an effect. Conversely, a symmetric linear map with the quadratic effect
bounds gives a genuine two-outcome POVM, including its complement.
-/

@[expose] public section

noncomputable section

open Cslib.Quantum (POVM)
open scoped Matrix ComplexOrder

namespace QGCT.Quantum

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- Each outcome `a` is followed by the designated decision with probability `p a`. -/
def postprocess (M : POVM Ω ι) (p : Ω → ℝ) : Module.End ℂ (EuclideanSpace ℂ ι) :=
  ∑ a, (p a : ℂ) • Matrix.toEuclideanLin (M.effect a)

lemma prob_matrix (B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    prob (Matrix.toEuclideanLin B) v = (star v.ofLp ⬝ᵥ (B *ᵥ v.ofLp)).re := by
  rw [prob, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

theorem prob_postprocess (M : POVM Ω ι) (p : Ω → ℝ) (v : EuclideanSpace ℂ ι) :
    prob (postprocess M p) v = ∑ a, p a * M.prob v a := by
  rw [postprocess, prob, LinearMap.sum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact congrArg (p a * ·) (prob_matrix (M.effect a) v)

theorem postprocess_isEffect (M : POVM Ω ι) (p : Ω → ℝ) (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1) :
    IsEffect (postprocess M p) := by
  intro v
  rw [prob_postprocess, ← M.sum_prob]
  exact ⟨Finset.sum_nonneg fun a _ => mul_nonneg (hp a).1 (M.prob_nonneg v a),
    Finset.sum_le_sum fun a _ => mul_le_of_le_one_left (M.prob_nonneg v a) (hp a).2⟩

/-- The copy lower bound directly in the probabilities of an arbitrary CSLib
POVM, with any randomized classification of its outcomes. -/
theorem povm_copy_lower_bound {W : Type*} [Fintype W] [Nonempty W] [DecidableEq W]
    (k : ℕ) (f : W → Bool) (hunique : ∃! w, f w = true)
    (M : POVM Ω (Fin k → W × Bool)) (p : Ω → ℝ) (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1)
    (h₀ : 2 / 3 ≤ ∑ a, p a * M.prob (copies k (fun _ => false)) a)
    (hf : (∑ a, p a * M.prob (copies k f) a) ≤ 1 / 3) :
    Fintype.card W ≤ 18 * k := by
  apply unique_copy_lower_bound k f hunique _ (postprocess_isEffect M p hp)
  · simpa only [prob_postprocess] using h₀
  · simpa only [prob_postprocess] using hf

private theorem positive_matrix (A : Module.End ℂ (EuclideanSpace ℂ ι))
    (hs : A.IsSymmetric) (hA : IsEffect A) : (Matrix.toEuclideanLin.symm A).PosSemidef := by
  let B := Matrix.toEuclideanLin.symm A
  have hB : Matrix.toEuclideanLin B = A := LinearEquiv.apply_symm_apply _ _
  have hh : B.IsHermitian := Matrix.isSymmetric_toEuclideanLin_iff.mp (hB.symm ▸ hs)
  apply Matrix.posSemidef_iff_dotProduct_mulVec_of_complex.mpr
  intro x
  apply Complex.nonneg_iff.mpr
  constructor
  · have h := (hA (WithLp.toLp 2 x)).1
    rw [← hB, prob_matrix] at h
    exact h
  · exact (Matrix.isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex.mp hh x).symm

/-- Realization of a symmetric effect as a normalized two-outcome measurement.
The outcome `true` is the designated decision. -/
def binaryPOVM (A : Module.End ℂ (EuclideanSpace ℂ ι))
    (hs : A.IsSymmetric) (hA : IsEffect A) : POVM Bool ι where
  effect b := Matrix.toEuclideanLin.symm (if b then A else 1 - A)
  posSemidef b := by
    cases b
    · exact positive_matrix _ (LinearMap.IsSymmetric.one.sub hs) hA.compl
    · exact positive_matrix _ hs hA
  sum_effect := by
    rw [Fintype.sum_bool]
    apply Matrix.toEuclideanLin.injective
    rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_one]
    change A + (1 - A) = 1
    exact add_sub_cancel _ _

theorem binaryPOVM_prob (A : Module.End ℂ (EuclideanSpace ℂ ι))
    (hs : A.IsSymmetric) (hA : IsEffect A) (v : EuclideanSpace ℂ ι) :
    (binaryPOVM A hs hA).prob v true = prob A v := by
  change (star v.ofLp ⬝ᵥ (Matrix.toEuclideanLin.symm A *ᵥ v.ofLp)).re = _
  rw [← prob_matrix, LinearEquiv.apply_symm_apply]

end QGCT.Quantum
