module

public import QGCT.Invariants.Classification

/-!
# Abelian motions and one mark

The matrices S(i) P S(j) form a basis indexed by the product group.
The coefficients of any operator commuting with all motions are
constant on antidiagonals in this basis.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Matrix Finset

namespace QGCT.Generation

structure Table (G W : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Fintype W] [DecidableEq W] where
  flow : G → Matrix W W ℂ
  pin : Matrix W W ℂ
  zero : flow 0 = 1
  add : ∀ i j, flow (i+j) = flow i * flow j
  moment : G → ℂ
  squeeze : ∀ i, pin * flow i * pin = moment i • pin
  score : Matrix W W ℂ →ₗ[ℂ] Matrix G G ℂ
  delta : ∀ i j, score (flow i * pin * flow j) = .single i j 1
  complete : ∀ A, A = ∑ i, ∑ j, score A i j • (flow i * pin * flow j)

namespace Table

variable {G W : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype W] [DecidableEq W] (T : Table G W)

def cell (i j : G) := T.flow i * T.pin * T.flow j

theorem reconstruction (A : Matrix W W ℂ) :
    A = ∑ i, ∑ j, T.score A i j • T.cell i j := T.complete A

theorem step_left (k i j : G) : T.flow k * T.cell i j = T.cell (k+i) j := by
  rw [cell,cell,T.add]
  simp only [Matrix.mul_assoc]

theorem step_right (k i j : G) : T.cell i j * T.flow k = T.cell i (j+k) := by
  rw [cell,cell,T.add,Matrix.mul_assoc]

theorem entry (i j a b : G) :
    T.score (T.cell i j) a b = if i = a ∧ j = b then 1 else 0 := by
  rw [cell,T.delta,Matrix.single_apply]

theorem left (A : Matrix W W ℂ) (k i j : G) :
    T.score (T.flow k * A) (k+i) j = T.score A i j := by
  conv_lhs => rw [T.reconstruction A]
  simp only [Finset.mul_sum,Matrix.mul_smul,T.step_left,map_sum,map_smul,Matrix.sum_apply,
    Matrix.smul_apply,T.entry,add_right_inj,smul_eq_mul,mul_ite,mul_one,mul_zero]
  simp [ite_and]

theorem right (A : Matrix W W ℂ) (k i j : G) :
    T.score (A * T.flow k) i (j+k) = T.score A i j := by
  conv_lhs => rw [T.reconstruction A]
  simp only [Finset.sum_mul,Matrix.smul_mul,T.step_right,map_sum,map_smul,Matrix.sum_apply,
    Matrix.smul_apply,T.entry,add_left_inj,smul_eq_mul,mul_ite,mul_one,mul_zero]
  simp [ite_and]

def Fixed (A : Matrix W W ℂ) := ∀ k, T.flow k * A = A * T.flow k

theorem symmetric {A : Matrix W W ℂ} (h : T.Fixed A) (i j : G) :
    T.score A i j = T.score A j i := by
  rw [← T.left A (j-i),h,sub_add_cancel]
  simpa [add_comm] using T.right A (j-i) j i

theorem commute (i : G) : T.Fixed (T.flow i) := by
  intro k
  rw [← T.add,← T.add,add_comm]

end Table
end QGCT.Generation
