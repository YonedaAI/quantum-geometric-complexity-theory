module

public import QGCT.Ensemble.Trace

/-!
# Removing the scalar phase of a change of quantum basis
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset Real
open QGCT.Torsion QGCT.Control

namespace QGCT.Ensemble

variable {A B Q : Spin}

theorem scalar (hq : Qᴴ * Q = 1) :
    ∃ V : Spin, Special V ∧ ∀ A, V * A * Vᴴ = Q * A * Qᴴ := by
  have hd : conj Q.det * Q.det = 1 := by
    rw [← Complex.star_def,← det_conjTranspose,← det_mul,hq,det_one]
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (conj Q.det) (by decide : 0 < 2)
  have hu : ‖Q.det‖ = 1 := by
    have h := congrArg norm hd
    rw [norm_mul,Complex.norm_conj,show ‖(1:ℂ)‖ = 1 by simp] at h
    nlinarith [norm_nonneg Q.det]
  have hn : ‖z‖ = 1 := by
    have h := congrArg norm hz
    rw [norm_pow,Complex.norm_conj,hu] at h
    nlinarith [norm_nonneg z]
  have hm : z * star z = 1 := by
    rw [Complex.star_def,← Complex.inv_eq_conj hn,mul_inv_cancel₀]
    exact norm_ne_zero_iff.mp (by simp [hn])
  refine ⟨z • Q,⟨?_,?_⟩,?_⟩
  · rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      mul_comm (star z),hm,one_smul,hq]
  · rw [det_smul,Fintype.card_fin,hz,hd]
  intro A
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,hm,one_smul]

theorem align {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (he : z.re = w.re) :
    ∃ V, Special V ∧ V * axis z * Vᴴ = axis w := by
  have hh : z.im^2 = w.im^2 := by
    have hs := circle hz
    rw [he] at hs
    linarith [circle hw]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h
  · have := Complex.ext he h
    exact ⟨1,identity,by simp [this]⟩
  have hv : Special (frame 0 1) := frame_special (by simp)
  have hh : w = conj z := Complex.ext (by simp [he]) (by simp [h])
  refine ⟨frame 0 1,hv,?_⟩
  rw [hh]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_two] <;> simp [axis,frame]

theorem chained {U V : Spin} :
    (V*U) * A * (V*U)ᴴ = V * (U * A * Uᴴ) * Vᴴ := by
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem same_trace (ha : Special A) (hb : Special B) (he : half A = half B) :
    ∃ V, Special V ∧ V * A * Vᴴ = B := by
  obtain ⟨Q,z,hz,hQ⟩ := eigenbasis ha
  obtain ⟨R,w,hw,hR⟩ := eigenbasis hb
  have h : z.re = w.re := by rwa [← half_axis,← half_axis w,← hQ,← hR,half_switch,half_switch]
  obtain ⟨V,hv,hV⟩ := align hz hw h
  obtain ⟨X,hx,hX⟩ := scalar (Q := Q.val) (Unitary.coe_star_mul_self Q)
  obtain ⟨Y,hy,hY⟩ := scalar (Q := (star R).val) (Unitary.coe_star_mul_self (star R))
  refine ⟨Y*(V*X),hy.mul (hv.mul hx),?_⟩
  rw [chained,chained,hX]
  change Y * (V * switch Q A * Vᴴ) * Yᴴ = B
  rw [hQ,hV,hY,← hR]
  exact restore R B

end QGCT.Ensemble
