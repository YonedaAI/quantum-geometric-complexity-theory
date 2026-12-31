module

public import QGCT.Control.Phase

/-!
# Continuous mixing from one additional axis
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion

namespace QGCT.Control

variable {Q A : Spin} {S : Submonoid Spin}

def spread (Q : Spin) := 2 * ‖Q 0 0‖ * ‖Q 1 0‖

theorem transition (hq : Qᴴ * Q = 1) (z : ℂ) :
    (Q * axis z * Qᴴ) 0 1 = Q 0 0 * conj (Q 1 0) * (z - conj z) := by
  have he := congrArg (fun M : Spin => M 0 1) (other hq)
  simp only [Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply] at he
  simp at he
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  simp [axis,frame]
  linear_combination conj z * he

theorem transition_norm (hq : Qᴴ * Q = 1) (z : ℂ) :
    ‖(Q * axis z * Qᴴ) 0 1‖ = spread Q * |z.im| := by
  rw [transition hq,Complex.sub_conj,norm_mul,norm_mul,norm_mul,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    Complex.norm_conj,spread]
  ring

theorem select_phase {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ |z.im| = x := by
  obtain ⟨w,hw⟩ := Rotor.real_part (x := x) (by rwa [abs_of_nonneg hx])
  refine ⟨(w : ℂ)*Complex.I,by rw [norm_mul,Circle.norm_coe,Complex.norm_I,one_mul],?_⟩
  simp [hw,abs_of_nonneg hx]

theorem ContainsAxis.near (h : ContainsAxis S) (hq : Qᴴ * Q = 1)
    (hm : Q ∈ S) (hi : Qᴴ ∈ S) (hp : 0 < spread Q) (ha : Special A)
    (hb : ‖A 0 1‖ ≤ spread Q) : A ∈ S := by
  obtain ⟨z,hz,he⟩ := select_phase (div_nonneg (norm_nonneg _) hp.le)
    ((div_le_one hp).mpr hb)
  apply h.move ((axis_special hz).change hq) ha _
    (S.mul_mem (S.mul_mem hm (h _ hz)) hi)
  rw [transition_norm hq,he,mul_div_cancel₀ _ hp.ne']

end QGCT.Control
