module

public import QGCT.Control.Spin
public import QGCT.Rotor.Density

/-!
# Matching the two phases of an arbitrary qubit gate
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion

namespace QGCT.Control

def axis (z : ℂ) : Spin := frame z 0

theorem axis_special {z : ℂ} (h : ‖z‖ = 1) : Special (axis z) :=
  frame_special (by simp [h])

theorem axis_sum (z w : ℂ) : axis z * axis w = axis (z*w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axis,frame,Matrix.mul_apply,Fin.sum_univ_two]

theorem axis_one : axis 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axis,frame]

theorem axis_pow (z : ℂ) (k : ℕ) : axis z ^ k = axis (z^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero,axis_one]
  | succ k ih => rw [pow_succ,ih,axis_sum,pow_succ]

theorem phase_of_norm {x y : ℂ} (he : ‖x‖ = ‖y‖) : ∃ u : ℂ, ‖u‖ = 1 ∧ u*x = y := by
  by_cases hx : x = 0
  · rw [hx,norm_zero] at he
    exact ⟨1,norm_one,by rw [hx,norm_eq_zero.mp he.symm,mul_zero]⟩
  exact ⟨y/x,by rw [norm_div,← he,div_self (norm_ne_zero_iff.mpr hx)],div_mul_cancel₀ _ hx⟩

theorem phase_pair {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ l r : ℂ, ‖l‖ = 1 ∧ ‖r‖ = 1 ∧ l*r = u ∧ l*conj r = v := by
  obtain ⟨l,hl⟩ := IsAlgClosed.exists_pow_nat_eq (u*v) (by decide : 0 < 2)
  have hl' : ‖l‖ = 1 := by
    have hk := congrArg norm hl
    rw [norm_pow,norm_mul,hu,hv] at hk
    nlinarith [norm_nonneg l]
  have hn : ‖u/l‖ = 1 := by rw [norm_div,hu,hl',div_one]
  have h₀ : l ≠ 0 := norm_ne_zero_iff.mp (by rw [hl']; norm_num)
  have h₁ : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  refine ⟨l,u/l,hl',hn,mul_div_cancel₀ _ h₀,?_⟩
  rw [← Complex.inv_eq_conj hn,inv_div,← mul_div_assoc,← sq,hl,mul_div_cancel_left₀ _ h₁]

variable {A B : Spin}

theorem orbit (ha : Special A) (hb : Special B) (he : ‖A 0 1‖ = ‖B 0 1‖) :
    ∃ l r : ℂ, ‖l‖ = 1 ∧ ‖r‖ = 1 ∧ axis l * A * axis r = B := by
  have he' : ‖A 0 0‖ = ‖B 0 0‖ := by
    have h := ha.unit
    rw [he] at h
    nlinarith [hb.unit,norm_nonneg (A 0 0),norm_nonneg (B 0 0)]
  obtain ⟨u,hu,hu'⟩ := phase_of_norm he'
  obtain ⟨v,hv,hv'⟩ := phase_of_norm he
  obtain ⟨l,r,hl,hr,e,f⟩ := phase_pair hu hv
  refine ⟨l,r,hl,hr,Special.unique (((axis_special hl).mul ha).mul (axis_special hr)) hb ?_ ?_⟩
  · simp only [Matrix.mul_apply,Fin.sum_univ_two]
    simp [axis,frame]
    rw [← hu',← e]
    ring
  · simp only [Matrix.mul_apply,Fin.sum_univ_two]
    simp [axis,frame]
    rw [← hv',← f]
    ring

def ContainsAxis (S : Submonoid Spin) := ∀ z : ℂ, ‖z‖ = 1 → axis z ∈ S

theorem ContainsAxis.move {S : Submonoid Spin} (h : ContainsAxis S)
    (ha : Special A) (hb : Special B) (he : ‖A 0 1‖ = ‖B 0 1‖) (hA : A ∈ S) : B ∈ S := by
  obtain ⟨l,r,hl,hr,rfl⟩ := orbit ha hb he
  exact S.mul_mem (S.mul_mem (h l hl) hA) (h r hr)

end QGCT.Control
