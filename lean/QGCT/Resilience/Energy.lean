module

public import QGCT.Holography.Encoding
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Trace

/-!
# Energy of a distorted observable and orthogonal restriction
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

def energy (T : Matrix A W ℂ) : ℝ := (T * Tᴴ).trace.re

theorem hs (T : Matrix A W ℂ) : energy T = ‖T‖^2 := by
  rw [energy,←Matrix.frobenius_norm_sq_eq_trace]
  change ((‖T‖:ℂ)^2).re = _
  rw [←Complex.ofReal_pow,Complex.ofReal_re]

theorem positive (T : Matrix A W ℂ) : 0 ≤ energy T := by rw [hs]; exact sq_nonneg _

theorem product (T : Matrix A W ℂ) (U : Matrix W I ℂ) :
    energy (T*U) ≤ energy T * energy U := by
  rw [hs,hs,hs,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul T U) _

theorem gram (T : Matrix A W ℂ) : energy T = (Tᴴ * T).trace.re := by
  rw [energy,trace_mul_comm]

def Orth (P : Matrix W W ℂ) := Pᴴ = P ∧ P * P = P

theorem Orth.price {P : Matrix W W ℂ} (h : Orth P) : energy P = P.rank := by
  have hi : IsIdempotentElem P.mulVecLin := by
    change P.mulVecLin.comp P.mulVecLin = _
    rw [← Matrix.mulVecLin_mul,h.2]
  have he : P.trace = (P.rank:ℂ) := by
    rw [← Matrix.trace_mulVecLin_eq,((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hi).trace,
      Matrix.finrank_range_mulVecLin]
  rw [energy,h.1,h.2,he,Complex.natCast_re]

theorem Orth.split {P : Matrix W W ℂ} (h : Orth P) (T : Matrix A W ℂ) :
    energy (T*P) + energy (T - T*P) = energy T := by
  have he : T * P * (T*P)ᴴ = T * P * Tᴴ := by
    rw [conjTranspose_mul,h.1,←Matrix.mul_assoc,Matrix.mul_assoc T P P,h.2]
  have hh : T * (T * P)ᴴ = T * P * Tᴴ := by
    rw [conjTranspose_mul,h.1,Matrix.mul_assoc]
  rw [energy,energy,energy,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    he,hh,sub_self,sub_zero,Matrix.trace_sub,Complex.sub_re]
  ring

theorem Orth.residual {P : Matrix W W ℂ} (h : Orth P)
    (X Y : Matrix A W ℂ) (hy : Y*P = Y) :
    energy X ≤ energy (X*P) + energy (X-Y) := by
  have hu := h.split (X-Y)
  rw [Matrix.sub_mul,hy,sub_sub_sub_cancel_right] at hu
  linarith only [h.split X,hu,positive (X*P-Y)]
end QGCT.Resilience
