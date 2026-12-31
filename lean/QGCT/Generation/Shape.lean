module

public import QGCT.Generation.Travel

/-!
# Every word either moves or collapses onto one cell

A second and every subsequent mark only adds a scalar moment
between the two exterior pieces of evolution.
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
variable {α : Type*} (D : Travel G α) (b : ℕ)

theorem collapse (i j : G) :
    T.pin * T.cell i j = T.moment i • T.cell 0 j := by
  rw [cell,cell,T.zero,one_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,T.squeeze,Matrix.smul_mul]

theorem shape (l : List (Option α)) :
    (∃ i, run (T.act D T.pin) l = T.flow i ∧ D.dist i ≤ spend (charge D b) l) ∨
    (∃ i j, ∃ r : ℂ, run (T.act D T.pin) l = r • T.cell i j ∧
      D.dist i + b + D.dist j ≤ spend (charge D b) l) := by
  induction l with
  | nil => exact Or.inl ⟨0,T.zero.symm,D.zero.le⟩
  | cons a l ih =>
    change (∃ i, T.act D T.pin a * run (T.act D T.pin) l = T.flow i ∧
      D.dist i ≤ charge D b a + spend (charge D b) l) ∨
      (∃ i j, ∃ r : ℂ, T.act D T.pin a * run (T.act D T.pin) l = r • T.cell i j ∧
        D.dist i + b + D.dist j ≤ charge D b a + spend (charge D b) l)
    rcases ih with ⟨i,he,hc⟩|⟨i,j,r,he,hc⟩ <;> rw [he] <;> cases a
    · right
      refine ⟨0,i,1,?_,?_⟩
      · rw [act,cell,T.zero,one_mul,one_smul]
      rw [charge,D.zero]
      omega
    · rename_i x
      left
      refine ⟨D.move x+i,(T.add _ _).symm,?_⟩
      exact (D.triangle x i).trans (Nat.add_le_add_left hc _)
    · right
      refine ⟨0,j,r*T.moment i,?_,?_⟩
      · rw [act,Matrix.mul_smul,T.collapse,smul_smul]
      rw [charge,D.zero]
      omega
    · rename_i x
      right
      refine ⟨D.move x+i,j,r,?_,?_⟩
      · rw [act,Matrix.mul_smul,T.step_left]
      rw [charge]
      have := D.triangle x i
      omega

theorem blind {d : ℕ} {i j : G} (h : d < D.dist i + b + D.dist j)
    {A : Matrix W W ℂ} (ha : A ∈ T.room D b d) :
    T.score A i j = T.score A j i := by
  unfold room budget at ha
  induction ha using Submodule.span_induction with
  | mem A ha =>
    obtain ⟨l,hl,rfl⟩ := ha
    rcases T.shape D b l with ⟨k,hk,_⟩|⟨x,y,r,he,hc⟩
    · rw [hk]
      exact T.symmetric (T.commute _) _ _
    have hn : ¬(x = i ∧ y = j) := by rintro ⟨rfl,rfl⟩; omega
    have hn' : ¬(x = j ∧ y = i) := by rintro ⟨rfl,rfl⟩; omega
    simp only [he,map_smul,Matrix.smul_apply,T.entry,ite_eq_right hn,ite_eq_right hn']
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add,Matrix.add_apply,Matrix.add_apply,hx,hy]
  | smul _ _ _ hx => rw [map_smul,Matrix.smul_apply,Matrix.smul_apply,hx]

end Table
end QGCT.Generation
