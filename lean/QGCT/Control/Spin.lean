module

public import QGCT.Torsion.Dichotomy
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Special unitary coordinates on a qubit
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion

namespace QGCT.Control

def Special (A : Spin) : Prop := Aᴴ * A = 1 ∧ A.det = 1

def frame (a b : ℂ) : Spin := !![a,b;-conj b,conj a]

variable {A B Q : Spin}

theorem other (h : Aᴴ * A = 1) : A * Aᴴ = 1 := mul_eq_one_comm.mp h

theorem combine (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) :
    (A * B)ᴴ * (A * B) = 1 := by
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Bᴴ,ha,Matrix.mul_one,hb]

theorem repeat_unitary (ha : Aᴴ * A = 1) (n : ℕ) : (A ^ n)ᴴ * A ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact combine ih ha

theorem Special.mul (ha : Special A) (hb : Special B) : Special (A * B) :=
  ⟨combine ha.1 hb.1,by rw [det_mul,ha.2,hb.2,one_mul]⟩

theorem Special.adjoint (ha : Special A) : Special Aᴴ :=
  ⟨by rw [conjTranspose_conjTranspose,other ha.1],by rw [det_conjTranspose,ha.2,star_one]⟩

theorem cancel_det (h : Qᴴ * Q = 1) (A : Spin) : (Q * A * Qᴴ).det = A.det := by
  rw [det_mul,det_mul,mul_comm Q.det,mul_assoc,← det_mul,other h,det_one,mul_one]

theorem Special.change (ha : Special A) (h : Qᴴ * Q = 1) : Special (Q * A * Qᴴ) :=
  ⟨combine (combine h ha.1) (by rw [conjTranspose_conjTranspose,other h]),
    (cancel_det h A).trans ha.2⟩

theorem Special.shape (h : Special A) : A = frame (A 0 0) (A 0 1) := by
  have hi := Matrix.inv_eq_left_inv h.1
  rw [Matrix.inv_def,h.2,Ring.inverse_one,one_smul,Matrix.adjugate_fin_two] at hi
  have hu := congrArg (fun X : Spin => X 0 0) hi
  have hv := congrArg (fun X : Spin => X 0 1) hi
  simp at hu hv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame,hu]
  simpa using (congrArg (starRingEnd ℂ) hv).symm

theorem Special.unit (h : Special A) : ‖A 0 0‖^2 + ‖A 0 1‖^2 = 1 := by
  have hd := h.2
  rw [h.shape,frame,det_fin_two] at hd
  simp only [of_apply,cons_val_zero,cons_val_one,mul_neg,
    sub_neg_eq_add,Complex.mul_conj,Complex.normSq_eq_norm_sq] at hd
  exact_mod_cast hd

theorem Special.unique (ha : Special A) (hb : Special B)
    (h : A 0 0 = B 0 0) (k : A 0 1 = B 0 1) : A = B := by
  rw [ha.shape,h,k,← hb.shape]

theorem frame_special {a b : ℂ} (h : ‖a‖^2 + ‖b‖^2 = 1) : Special (frame a b) := by
  have hi : a * conj a + b * conj b = 1 := by
    rw [Complex.mul_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq,← Complex.ofReal_add,h,Complex.ofReal_one]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,frame] <;> first | ring1 | linear_combination hi
  · simpa [det_fin_two,frame] using hi

end QGCT.Control
