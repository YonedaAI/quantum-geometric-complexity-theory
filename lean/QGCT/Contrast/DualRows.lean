module

public import QGCT.Contrast.Supporting

/-!
# Biorthogonal coordinates for both optimal families
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Contrast

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Factorization
variable {n : ℕ} [NeZero n]

def Free (y : Fin n → H) := ∀ j, ∃ u : H, ∀ k, ⟪u,y k⟫ = if j = k then 2 else 0

omit [NeZero n] in
theorem Free.equal {y : Fin n → H} (hy : Free y) {f g : Fin n → ℝ}
    (h : (∑ j, f j • y j) = (∑ j, g j • y j)) : f = g := by
  ext j
  obtain ⟨u,hu⟩ := hy j
  have he := congrArg (fun v => ⟪u,v⟫) h
  simp only [inner_sum,real_inner_smul_right,hu,mul_ite,mul_zero,sum_ite_eq,
    mem_univ,ite_true] at he
  linarith

theorem free_right (n : ℕ) [NeZero n] : Free (right (n:=n)) := by
  intro j
  by_cases h : j.val = 0
  · let l : Fin n := ⟨n-1, by have := NeZero.pos n;omega⟩
    refine ⟨left j + left l,fun k => ?_⟩
    have hl : k ≤ l := show k.val ≤ n-1 by omega
    have he : k ≤ j ↔ j = k := by rw [Fin.le_def,Fin.ext_iff]; omega
    simp only [inner_add_left,factor,factor,sign,he,ite_eq_left hl]
    split <;> norm_num
  let l : Fin n := ⟨j.val-1,by omega⟩
  refine ⟨left j - left l,fun k => ?_⟩
  simp only [inner_sub_left,factor,factor,sign, Fin.ext_iff,Fin.le_def]
  simp only [l]
  split_ifs <;> first | norm_num1; done | omega

theorem free_left (n : ℕ) [NeZero n] : Free (left (n:=n)) := by
  intro j
  by_cases h : j.val+1 < n
  · let l : Fin n := ⟨j.val+1,h⟩
    refine ⟨right j - right l,fun k => ?_⟩
    simp only [real_inner_comm (left k),inner_sub_right,factor,factor,sign,Fin.ext_iff,Fin.le_def]
    simp only [l]
    split_ifs <;> first | norm_num1; done | omega
  refine ⟨right j + right 0,fun k => ?_⟩
  have he : j ≤ k ↔ j = k := by rw [Fin.le_def,Fin.ext_iff]; omega
  simp only [real_inner_comm (left k),inner_add_right,factor,factor,sign,he,ite_eq_left (Fin.zero_le k)]
  split <;> norm_num

theorem exact_left (i : Fin n) : ‖left i‖^2 = width n := wave_energy _
theorem exact_right (j : Fin n) : ‖right j‖^2 = width n := wave_energy _
end QGCT.Contrast
