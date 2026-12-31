module

public import QGCT.Continuum.Cancel

/-!
# Isolate the transverse direction by two involutions
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion QGCT.Control

open QGCT.Ensemble

namespace QGCT.Continuum

open scoped Matrix.Norms.L2Operator
open Filter Topology CStarRing NormedSpace

def trans (t : Site) (A : Spin) :=
  B t * A * B t - Z t * (B t * A * B t) * Z t

theorem Z_square : Z * Z = 1 := by simpa only [Z_reverse] using Z_unit.1

theorem B_square : B * B = 1 := by simpa only [reverse_B] using B_unit.1

theorem trans_H (t : Site) : trans t H = mix t • frame 0 (4*c) := by
  rw [trans,H,Z_apply,B_apply,frame_scale]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame,reflect,mix,conj_c,map_ofNat] <;> ring

theorem trans_cancel (n : ℕ) (t : Site) :
    trans t (V n t) = x n t • trans t (correction n t) := by
  have hb : B t*B t = 1 := congrArg (fun X : Board => X t) B_square
  have hz : Z t*Z t = 1 := congrArg (fun X : Board => X t) Z_square
  have h := cancel n t
  rw [trans,trans,smul_sub,← smul_mul_assoc,← mul_smul_comm,
    ← smul_mul_assoc,← mul_smul_comm,← smul_mul_assoc,← mul_smul_comm,← h]
  simp only [mul_sub,sub_mul,mul_one,hb,hz]
  abel

theorem trans_joint (t : Site) :
    Tendsto (fun q : ℕ × Site => trans q.2 (correction q.1 q.2)) (track t)
      (𝓝 (trans t H)) := by
  have h : Tendsto Prod.snd (track t) (𝓝 t) := tendsto_snd
  have hb := B.continuous.continuousAt.tendsto.comp h
  have hz := Z.continuous.continuousAt.tendsto.comp h
  have hy := (hb.mul (correction_limit t)).mul hb
  exact hy.sub ((hz.mul hy).mul hz)

theorem trans_remainder (t : Site) :
    Tendsto (fun q : ℕ × Site => ((q.1:ℝ)*x q.1 q.2) •
      (trans q.2 (correction q.1 q.2) - trans q.2 H)) (track t) (𝓝 0) := by
  have he : Tendsto (fun q : ℕ × Site => trans q.2 H) (track t) (𝓝 (trans t H)) := by
    simp only [trans_H]
    exact (mix_continuous.continuousAt.tendsto.comp tendsto_snd).smul_const _
  have hh := ((trans_joint t).sub he).norm
  rw [sub_self,norm_zero] at hh
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) hh
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (x_nonneg _ _))]
  exact mul_le_of_le_one_left (norm_nonneg _) (normalized_le _ _)

end QGCT.Continuum
