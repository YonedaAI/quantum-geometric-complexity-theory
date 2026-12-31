module

public import QGCT.Control.Diagonal
public import QGCT.Control.Angles

/-!
# A noncommuting gate must mix the eigenspaces
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion

namespace QGCT.Control

def Diag (A : Spin) := A 0 1 = 0 ∧ A 1 0 = 0

theorem Diag.commutes {A B : Spin} (h : Diag A) (k : Diag B) : A*B = B*A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,h.1,h.2,k.1,k.2,mul_comm]

theorem axis_diag (z : ℂ) : Diag (axis z) := by simp [Diag,axis,frame]

theorem axis_nonreal {z : ℂ} (hz : ‖z‖ = 1) (hn : ¬ Returns (axis z)) :
    z ≠ conj z := by
  intro he
  apply hn
  have hh := Complex.inv_eq_conj hz
  have hu : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  refine ⟨2,by decide,?_⟩
  have h : z*z = 1 := by
    nth_rw 1 [he.trans hh.symm]
    exact inv_mul_cancel₀ hu
  rw [axis_pow,sq,h,axis_one]

theorem central {A : Spin} {z : ℂ} (hz : z ≠ conj z) (he : A * axis z = axis z * A) :
    Diag A := by
  have hu := congrArg (fun M : Spin => M 0 1) he
  have hv := congrArg (fun M : Spin => M 1 0) he
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at hu hv
  simp [axis,frame] at hu hv
  constructor
  · by_contra h
    exact hz ((mul_left_cancel₀ h (hu.trans (mul_comm _ _))).symm)
  · by_contra h
    exact hz (mul_left_cancel₀ h (hv.trans (mul_comm _ _)))

theorem mixed {A : Spin} (ha : Aᴴ * A = 1) (ht : A.trace ≠ 0) (hd : ¬ Diag A) :
    0 < spread A := by
  have hh := congrArg (fun M : Spin => M 0 1) ha
  have hk := congrArg (fun M : Spin => M 0 0) ha
  simp [Matrix.mul_apply,Fin.sum_univ_two] at hh hk
  have he : A 0 0 ≠ 0 := by
    intro h
    have hb : A 1 0 ≠ 0 := fun h' => by simp [h,h'] at hk
    have hu : A 1 1 = 0 := by simpa [h,hb] using hh
    exact ht (by rw [trace_fin_two,h,hu,add_zero])
  have hf : A 1 0 ≠ 0 := by
    intro h
    exact hd ⟨by simpa [h,he] using hh,h⟩
  exact mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr he)) (norm_pos_iff.mpr hf)

end QGCT.Control
