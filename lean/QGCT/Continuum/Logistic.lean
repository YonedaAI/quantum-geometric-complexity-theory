module

public import QGCT.Continuum.Recursion

/-!
# Exact transverse logistic recursion and uniform decay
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

open scoped Real

theorem a_recur (n : ℕ) (t : Site) :
    a (n+1) t = 1 - phase * (x n t:ℂ) := by
  have hu : ‖a n t‖^2 + ‖b n t‖^2 = 1 := (W_special n t).unit
  have hv : (‖a n t‖:ℂ)^2 + (‖b n t‖:ℂ)^2 = 1 := by exact_mod_cast hu
  have he : W n t = frame (a n t) (b n t) := (W_special n t).shape
  change (tick * W n t * tickᴴ * (W n t)ᴴ) 0 0 = _
  rw [he,x,Complex.ofReal_pow]
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  simp [frame,tick,phase_conj]
  rw [← Complex.conj_mul',← Complex.conj_mul'] at hv
  rw [← Complex.conj_mul']
  linear_combination hv

theorem b_recur (n : ℕ) (t : Site) : b (n+1) t = -phase * a n t * b n t := by
  have he : W n t = frame (a n t) (b n t) := (W_special n t).shape
  change (tick * W n t * tickᴴ * (W n t)ᴴ) 0 1 = _
  rw [he]
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  simp [frame,tick,phase_conj]
  ring

theorem logistic (n : ℕ) (t : Site) : x (n+1) t = x n t * (1-x n t) := by
  have hu : ‖a n t‖^2 + ‖b n t‖^2 = 1 := (W_special n t).unit
  simp only [x,b_recur,norm_mul,norm_neg,phase_norm,one_mul]
  linear_combination ‖b n t‖^2 * hu

theorem mix_nonneg (t : Site) : 0 ≤ mix t :=
  mul_nonneg t.property.1 (Real.sqrt_nonneg _)

theorem mix_sq (t : Site) : mix t ^ 2 = t.val^2 * (1-t.val^2) := by
  rw [mix,mul_pow,Real.sq_sqrt (by nlinarith [t.property.1,t.property.2])]

theorem initial_bound (t : Site) : x 0 t ≤ 1/4 := by
  rw [start_sq,mix_sq]
  nlinarith [sq_nonneg (t.val^2-1/2)]

theorem x_nonneg (n : ℕ) (t : Site) : 0 ≤ x n t := sq_nonneg _

theorem x_falls (t : Site) : Antitone (fun n => x n t) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [logistic]
  nlinarith [sq_nonneg (x n t)]

theorem x_bound (n : ℕ) (t : Site) : ((n:ℝ)+4)*x n t ≤ 1 := by
  induction n with
  | zero => norm_num; linarith [initial_bound t]
  | succ n ih =>
    have hu := mul_le_mul_of_nonneg_right ih
      (show 0 ≤ 1-x n t by linarith [x_falls t (Nat.zero_le n),initial_bound t])
    rw [logistic,Nat.cast_succ]
    nlinarith [sq_nonneg (x n t)]

end QGCT.Continuum
