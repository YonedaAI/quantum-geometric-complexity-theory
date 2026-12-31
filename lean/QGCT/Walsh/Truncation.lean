module

public import QGCT.Walsh.Quadratic

/-!
# Every subset of the real basis gives an approximation of controlled rank and norm
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Walsh

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry (panel panel_truth panel_length panel_decode series_vars panel_read)
open QGCT.Swap (resources)
open Matrix
variable {d n p q t r : ℕ} {f : Word → Bool}

open Factorization
open scoped RealInnerProductSpace
variable (J : Fin r ↪ BitString (d+d)) (a : ℝ)

def approximation : Board (d+d) :=
  Matrix.of fun x y => ∑ i, a * left (J i) x * right (J i) y

theorem rank_le : (approximation J a).rank ≤ r := by
  let X : Matrix (BitString (d+d)) (Fin r) ℝ := Matrix.of fun x i => a * left (J i) x
  let Y : Matrix (Fin r) (BitString (d+d)) ℝ := Matrix.of fun i y => right (J i) y
  have h : approximation J a = X * Y := by
    ext x y
    simp only [approximation,X,Y,Matrix.mul_apply,Matrix.of_apply]
  rw [h]
  exact (rank_mul_le_left _ _).trans (X.rank_le_card_width.trans_eq (Fintype.card_fin _))

def vector (a : ℝ) (f : Fin r → ℝ) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun j => Real.sqrt a * f j

theorem vector_norm {a : ℝ} (ha : 0 ≤ a) (f : Fin r → ℝ) (hf : ∀ i, (f i)^2 = 1) :
    ‖vector a f‖^2 = a*r := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [vector,WithLp.ofLp_toLp,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt ha,hf,
    mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem budget_le (ha : 0 ≤ a) : Budget (approximation J a) (a*r) := by
  refine ⟨Fin r,inferInstance,fun x => vector a (fun j => left (J j) x),
    fun y => vector a (fun j => right (J j) y),?_,?_,?_⟩
  · intro x y
    rw [PiLp.inner_apply]
    refine sum_congr rfl fun j _ => ?_
    simp only [Real.inner_apply,vector,WithLp.ofLp_toLp]
    rw [mul_mul_mul_comm,Real.mul_self_sqrt ha]
    ring
  · exact fun x => (vector_norm ha _ fun j => row_unit (J j) x).le
  exact fun y => (vector_norm ha _ fun j => col_unit (J j) y).le

theorem dot_right (x : BitString (d+d)) (j : Fin r) :
    ∑ y, approximation J a x y * right (J j) y =
      a * left (J j) x * (2:ℝ)^(d+d) := by
  simp only [approximation,Matrix.of_apply,sum_mul]
  rw [sum_comm]
  simp only [mul_assoc,←mul_sum,right_orthogonal,J.injective.eq_iff,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,ite_true]

theorem mass_row (x : BitString (d+d)) :
    ∑ y, (approximation J a x y)^2 =
    r * (a^2 * (2:ℝ)^(d+d)) := by
  calc
    _ = ∑ y, ∑ j, (a * left (J j) x) * (approximation J a x y * right (J j) y) := by
      refine sum_congr rfl fun y _ => ?_
      rw [sq]
      conv_lhs => rhs; rw [approximation,Matrix.of_apply]
      rw [mul_sum]
      exact sum_congr rfl (fun j _ => by ring)
    _ = ∑ _ : Fin r, a^2 * (2:ℝ)^(d+d) := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [←mul_sum,dot_right,←mul_assoc,←sq,mul_pow,row_unit,mul_one]
    _ = _ := by simp

theorem pairing_row (x : BitString (d+d)) :
    ∑ y, kernel false x y * approximation J a x y = r * (a * (2:ℝ)^d) := by
  simp only [approximation,Matrix.of_apply,mul_sum]
  rw [sum_comm]
  trans ∑ _ : Fin r, a * (2:ℝ)^d
  · refine sum_congr rfl fun j _ => ?_
    simp only [mul_left_comm (kernel false x _) (a*left (J j) x),←mul_sum,relation]
    rw [mul_mul_mul_comm,←sq,row_unit,mul_one]
  simp
end QGCT.Walsh
