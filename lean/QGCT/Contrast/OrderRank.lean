module

public import QGCT.Contrast.Rank

/-!
# An inverse by row differences for the signed order
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Contrast

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem isolate (k : Fin n) : ∃ u : Fin n → ℝ, ∀ j,
    ∑ i, u i * order n i j = if k = j then 2 else 0 := by
  by_cases h : k.val = 0
  · let l : Fin n := ⟨n-1,by omega⟩
    refine ⟨fun i => (if k = i then 1 else 0) + (if l = i then 1 else 0),fun j => ?_⟩
    have hl : j ≤ l := show j.val ≤ n-1 by omega
    have he : j ≤ k ↔ k = j := by rw [Fin.le_def,Fin.ext_iff];omega
    simp only [add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,
      order,Matrix.of_apply,sign,he,ite_eq_left hl]
    split <;> norm_num
  let l : Fin n := ⟨k.val-1,by omega⟩
  refine ⟨fun i => (if k = i then 1 else 0) - (if l = i then 1 else 0),fun j => ?_⟩
  simp only [sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true]
  simp only [order,Matrix.of_apply,sign,Fin.le_def,Fin.ext_iff,l]
  split_ifs <;> first | norm_num1;done | omega

open Matrix
theorem order_rank (n : ℕ) [NeZero n] : (order n).rank = n := by
  choose u hu using (isolate (n:=n))
  let D : Board n := Matrix.of u
  have hh : D * order n = (2:ℝ) • (1 : Board n) := by
    ext k j
    simp only [D,Matrix.mul_apply,Matrix.of_apply,hu,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,mul_ite,mul_one,mul_zero]
  have hl := rank_mul_le_right D (order n)
  rw [hh,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero two_ne_zero),
    rank_one,Fintype.card_fin] at hl
  exact le_antisymm (by simpa using (order n).rank_le_card_width) hl
end QGCT.Contrast
