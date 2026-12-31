module

public import QGCT.Generation.Table

/-!
# The missing diagonal entry

The sum of all cells with a fixed total displacement commutes with
every motion and is therefore already in their span.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Matrix Finset

namespace QGCT.Generation

namespace Table

variable {G W : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype W] [DecidableEq W] (T : Table G W)

theorem sandwich (i j : G) :
    T.cell i j * T.pin = T.moment j • (T.flow i * T.pin) := by
  rw [cell,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc T.pin,T.squeeze,Matrix.mul_smul]

theorem determines {A B : Matrix W W ℂ} (ha : T.Fixed A) (hb : T.Fixed B)
    (he : A * T.pin = B * T.pin) : A = B := by
  have hh (i j : G) : A * T.cell i j = B * T.cell i j := by
    rw [cell,← Matrix.mul_assoc,← Matrix.mul_assoc,← ha,Matrix.mul_assoc (T.flow i) A,he,
      ← Matrix.mul_assoc (T.flow i) B,hb,Matrix.mul_assoc B,Matrix.mul_assoc B]
  have hm : A * 1 = B * 1 := by
    rw [T.reconstruction 1]
    simp only [Finset.mul_sum,Matrix.mul_smul,hh]
  simpa using hm

theorem central {A : Matrix W W ℂ} (h : T.Fixed A) :
    A = ∑ i, ∑ j, (T.score A i j * T.moment j) • T.flow i := by
  apply T.determines h
  · intro k
    simp only [Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      congrArg (_ • ·) (T.commute i k)
  conv_lhs => rw [T.reconstruction A]
  simp only [Finset.sum_mul,Matrix.smul_mul,T.sandwich,smul_smul]

def line (k : G) := ∑ i, T.cell i (k-i)

theorem line_fixed (k : G) : T.Fixed (T.line k) := by
  intro g
  simp only [line,Finset.mul_sum,Finset.sum_mul,T.step_left,T.step_right]
  refine Fintype.sum_equiv (Equiv.addLeft g) _ _ fun i => ?_
  simp only [Equiv.coe_addLeft]
  congr 1
  abel

theorem line_mem (S : Submodule ℂ (Matrix W W ℂ)) (h : ∀ k, T.flow k ∈ S) (k : G) :
    T.line k ∈ S := by
  rw [T.central (T.line_fixed k)]
  exact S.sum_mem fun i _ => S.sum_mem fun j _ => S.smul_mem _ (h i)

theorem corner (S : Submodule ℂ (Matrix W W ℂ)) (h : ∀ k, T.flow k ∈ S) (r : G)
    (h' : ∀ i, i ≠ r → T.cell i (r+r-i) ∈ S) : T.cell r r ∈ S := by
  have hl := T.line_mem S h (r+r)
  rw [line,← add_sum_erase _ _ (mem_univ r),add_sub_cancel_right] at hl
  exact (S.add_mem_iff_left (S.sum_mem fun i hi => h' i (mem_erase.mp hi).1)).mp hl

theorem full (S : Submodule ℂ (Matrix W W ℂ)) (h : ∀ i j, T.cell i j ∈ S) :
    S = ⊤ := by
  apply top_unique
  intro A _
  rw [T.reconstruction A]
  exact S.sum_mem fun i _ => S.sum_mem fun j _ => S.smul_mem _ (h i j)

end Table
end QGCT.Generation
