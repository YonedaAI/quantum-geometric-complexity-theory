module

public import QGCT.Control.Closure

/-!
# Trace coordinates for the projective qubit angle
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset Real
open QGCT.Torsion QGCT.Control

namespace QGCT.Ensemble

def half (A : Spin) : ℝ := A.trace.re / 2

def Central (A : Spin) : Prop := A = 1 ∨ A = -1

variable {A B : Spin}

theorem identity : Special 1 := by simp [Special]

@[simp] theorem half_one : half 1 = 1 := by norm_num [half]

@[simp] theorem half_neg (A : Spin) : half (-A) = -half A := by simp [half,neg_div]

@[simp] theorem half_switch (Q : BasisChange) (A : Spin) : half (switch Q A) = half A := by
  rw [half,switch_trace,half]

@[simp] theorem half_frame (a b : ℂ) : half (frame a b) = a.re := by
  simp [half,trace_fin_two,frame]

@[simp] theorem half_axis (z : ℂ) : half (axis z) = z.re := half_frame _ _

@[simp] theorem half_tilt (x : ℝ) : half (tilt x) = cos x := by rw [tilt,half_frame,Complex.ofReal_re]

theorem circle {z : ℂ} (h : ‖z‖ = 1) : z.re^2 + z.im^2 = 1 := by
  have hs := Complex.sq_norm z
  rw [Complex.normSq_apply,h] at hs
  nlinarith

theorem bounded (ha : Special A) : |half A| ≤ 1 := by
  obtain ⟨Q,z,hz,he⟩ := eigenbasis ha
  rw [← half_switch Q,he,half_axis]
  exact (Complex.abs_re_le_norm _).trans_eq hz

theorem square (ha : Special A) : half (A^2) = 2*(half A)^2-1 := by
  obtain ⟨Q,z,hz,he⟩ := eigenbasis ha
  rw [← half_switch Q,← half_switch Q A,sq,map_mul,he,axis_sum,half_axis,half_axis,
    Complex.mul_re]
  nlinarith [circle hz]

theorem central_iff (ha : Special A) : Central A ↔ (half A)^2 = 1 := by
  constructor
  · rintro (rfl|rfl) <;> simp
  obtain ⟨Q,z,hz,he⟩ := eigenbasis ha
  rw [← half_switch Q,he,half_axis]
  intro hr
  have hi : z.im = 0 := by nlinarith [circle hz]
  rcases sq_eq_one_iff.mp hr with h|h
  · left
    apply (switch Q).injective
    change switch Q A = switch Q 1
    rw [he,show z = 1 by apply Complex.ext <;> simp [h,hi],axis_one,map_one]
  right
  apply (switch Q).injective
  change switch Q A = switch Q (-1)
  rw [he,show z = -1 by apply Complex.ext <;> simp [h,hi],map_neg,map_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axis,frame]

theorem torsion (ha : Special A) : Central (A^2) ∧ ¬Central A ↔ half A = 0 := by
  have hs : Special (A^2) := by rw [sq]; exact ha.mul ha
  rw [central_iff hs,central_iff ha,square ha]
  constructor
  · rintro ⟨he,hn⟩
    rcases sq_eq_one_iff.mp he with h|h
    · exact (hn (by linarith)).elim
    nlinarith
  rintro he
  norm_num [he]

end QGCT.Ensemble
