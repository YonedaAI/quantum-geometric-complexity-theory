module

public import QGCT.Cycles.ProfileMoments
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Integer inclusion-exclusion on the space of marked rows

Multiplying each upper sum by the parity of its indexing set makes
the transformation involutive over the integers.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Signed

open Profiles

variable {I : Type*} [Fintype α] [DecidableEq α]

abbrev Weights (α : Type*) := Finset α → ℤ

def kernel (T U : Finset α) : ℤ := if T ⊆ U then (-1)^T.card else 0

def transform (a : Weights α) (T : Finset α) := ∑ U, kernel T U * a U

theorem kernel_square (T U : Finset α) :
    ∑ V, kernel T V * kernel V U = if T=U then (1 : ℤ) else 0 := by
  by_cases h : T ⊆ U
  · let F := univ.filter (fun V : Finset α => T ⊆ V ∧ V ⊆ U)
    have hh : ∑ V, kernel T V * kernel V U =
        ∑ V∈F, (-1 : ℤ)^T.card * (-1)^V.card := by
      unfold F
      rw [Finset.sum_filter]
      apply sum_congr rfl
      intro V _
      by_cases h₁ : T ⊆ V <;> by_cases h₂ : V ⊆ U <;> simp [kernel,h₁,h₂]
    rw [hh]
    have he : ∑ V∈F, (-1 : ℤ)^T.card * (-1)^V.card =
        ∑ W ∈ (U\T).powerset, (-1 : ℤ)^W.card := by
      refine Finset.sum_bij' (fun V _ => V\T) (fun W _ => T∪W) ?_ ?_ ?_ ?_ ?_
      · intro V hv
        exact mem_powerset.mpr (sdiff_subset_sdiff (mem_filter.mp hv).2.2 Subset.rfl)
      · intro W hw
        exact mem_filter.mpr ⟨mem_univ _,subset_union_left,union_subset h
          ((mem_powerset.mp hw).trans sdiff_subset)⟩
      · intro V hv
        exact union_sdiff_of_subset (mem_filter.mp hv).2.1
      · intro W hw
        ext i
        have hn (hi : i∈W) : i∉T := (mem_sdiff.mp (mem_powerset.mp hw hi)).2
        simp only [mem_sdiff,mem_union]
        exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨.inr h,hn h⟩⟩
      intro V hv
      have hs : (-1 : ℤ)^T.card * (-1)^T.card=1 := by rw [← mul_pow]; norm_num
      rw [← card_sdiff_add_card_eq_card (mem_filter.mp hv).2.1,pow_add,mul_left_comm,hs,mul_one]
    rw [he,sum_powerset_neg_one_pow_card]
    have he' : U\T=∅ ↔ T=U := by
      rw [sdiff_eq_empty_iff_subset]
      exact ⟨fun h' => Subset.antisymm h h',by rintro rfl; exact Subset.rfl⟩
    simp only [he']
  have hn : T≠U := fun he => h (he ▸ Subset.rfl)
  rw [ite_eq_right hn]
  apply sum_eq_zero
  intro V _
  by_cases hv : T ⊆ V
  · have ht : ¬V ⊆ U := fun ht => h (hv.trans ht)
    simp [kernel,ht]
  simp [kernel,hv]

theorem involution (a : Weights α) : transform (transform a)=a := by
  funext T
  unfold transform
  simp_rw [Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← Finset.sum_mul,kernel_square]
  simp

theorem transform_eq (a : Weights α) (T : Finset α) :
    transform a T=(-1)^T.card * ∑ U : Finset α with T ⊆ U, a U := by
  rw [transform,Finset.sum_filter,Finset.mul_sum]
  apply sum_congr rfl
  intro U _
  by_cases h : T ⊆ U <;> simp [kernel,h]

theorem transform_empty (a : Weights α) : transform a ∅=∑ U, a U := by
  simp [transform_eq]

def mass (a : Weights α) : ℤ := ∑ T, |a T|

theorem mass_transform (a : Weights α) :
    mass (transform a)=∑ T, |∑ U : Finset α with T ⊆ U, a U| := by
  simp [mass,transform_eq,abs_mul]

end Signed

end Switching

end QGCT.Cycles
