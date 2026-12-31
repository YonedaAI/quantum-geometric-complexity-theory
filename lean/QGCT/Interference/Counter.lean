module

public import QGCT.Interference.Dilation

/-!
# No wraparound before the first complete passage
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Interference

open Matrix QGCT.Cycles.Switching
variable {α X : Type*} [Fintype X] [DecidableEq X] (S : Set α)

variable (h : ℕ) (D : Network α X) (s t : X)

theorem advance_of_lt (i : Counter h) (hi : i.val < h) :
    (finRotate (h+1) i).val = i.val+1 := by
  obtain ⟨j,hj⟩ := i
  exact congrArg Fin.val (finRotate_of_lt hi)

theorem empty_above (i : Counter h) (hi : D.length < i.val) :
    transport (shift S h) D (i,t) (0,s) = 0 := by
  induction D using List.reverseRecOn generalizing i t with
  | nil =>
    have hn : i ≠ 0 := by rintro rfl;simp at hi
    simp [hn]
  | append_singleton D g ih =>
    simp only [List.length_append,List.length_cons,List.length_nil,zero_add] at hi
    rw [last,Matrix.mul_apply]
    apply sum_eq_zero
    rintro ⟨j,y⟩ _
    by_cases hj : D.length < j.val
    · rw [ih y j hj,mul_zero]
    have hh := advance_of_lt h j (by omega)
    have hne : i ≠ j := fun e => by have := congrArg Fin.val e; omega
    have hr : i ≠ finRotate (h+1) j := fun e => by have := congrArg Fin.val e; omega
    rw [shift_entry,ite_eq_right hne,ite_eq_right hr,zero_add,zero_mul]

theorem first_block (hh : D.length ≤ h) :
    transport (shift S h) D (0,t) (0,s) = transport (projection S) D t s := by
  induction D using List.reverseRecOn generalizing t with
  | nil => simp [Matrix.one_apply]
  | append_singleton D g ih =>
    simp only [List.length_append,List.length_cons,List.length_nil,zero_add] at hh
    rw [last,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single_of_mem 0 (mem_univ _),
      last,Matrix.mul_apply]
    · apply sum_congr rfl
      intro x _
      have hn : (0:Counter h) ≠ finRotate (h+1) 0 := by
        intro he
        have hs := advance_of_lt h 0 (by simp;omega)
        rw [←he] at hs
        simp at hs
      rw [shift_entry,ite_eq_left rfl,ite_eq_right hn,add_zero,ih x (by omega)]
    intro j _ hj
    refine sum_eq_zero fun y _ => ?_
    by_cases ht : D.length < j.val
    · rw [empty_above S h D s y j ht,mul_zero]
    have hn : (0:Counter h) ≠ finRotate (h+1) j := by
      intro he
      have hs := advance_of_lt h j (by omega)
      rw [←he,Fin.val_zero] at hs
      omega
    rw [shift_entry,ite_eq_right (Ne.symm hj),ite_eq_right hn,zero_add,zero_mul]

theorem rational_walk :
    transport (projection S) D t s = (transport (mean S) D t s : ℚ) := by
  induction D generalizing s with
  | nil => by_cases ht : t=s <;> simp [ht]
  | cons g D ih =>
    rw [transport_cons,transport_cons,Matrix.mul_apply,Matrix.mul_apply,Rat.cast_sum]
    apply sum_congr rfl
    intro j _
    simp [ih,projection]
end QGCT.Interference
