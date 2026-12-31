module

public import QGCT.Cycles.SignedCodim
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Monotonicity of the mean absolute value of independent signed sums

The proof uses integer sums over all subsets. In each coordinate
the two possible signs give twice the larger absolute value.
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

namespace Codim
variable {R T : Finset α} {a b : α → ℤ} {z : ℤ}

def signed (R : Finset α) (a : α → ℤ) (T : Finset α) :=
  ∑ i∈R, if i∈T then a i else -a i

def integral (R : Finset α) (a : α → ℤ) (z : ℤ) :=
  ∑ T∈R.powerset, |z+signed R a T|

omit [Fintype α] in
theorem signed_ignore {i : α} (hi : i∉R) :
    signed R a (insert i T)=signed R a T := by
  apply sum_congr rfl
  intro j hj
  have he : j≠i := by rintro rfl; contradiction
  simp [he]

omit [Fintype α] in
theorem integral_insert {i : α} (hi : i∉R) :
    integral (insert i R) a z=integral R a (z-a i)+integral R a (z+a i) := by
  unfold integral
  rw [sum_powerset_insert hi]
  congr 1
  · apply sum_congr rfl
    intro T hT
    have ht : i∉T := notMem_mono (mem_powerset.mp hT) hi
    simp [signed,sum_insert hi,ht,sub_eq_add_neg,add_assoc]
  apply sum_congr rfl
  intro T _
  have hh : signed (insert i R) a (insert i T)=a i+signed R a T := by
    rw [← signed_ignore (a:=a) (T:=T) hi]
    simp only [signed,sum_insert hi,mem_insert_self,↓reduceIte]
  rw [hh,add_assoc]

theorem pair_abs (x y : ℤ) : |x-y|+|x+y| = 2*max |x| |y| := by
  simp only [abs_eq_max_neg]
  omega

omit [Fintype α] in
theorem integral_pair {x y : ℤ} (h : |x| ≤ |y|) :
    integral R a (z-x)+integral R a (z+x) ≤
      integral R a (z-y)+integral R a (z+y) := by
  unfold integral
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro T _
  have he (v : ℤ) :
      |z-v+signed R a T|+|z+v+signed R a T|=2*max |z+signed R a T| |v| := by
    rw [show z-v+signed R a T=z+signed R a T-v by ring,
      show z+v+signed R a T=z+signed R a T+v by ring,pair_abs]
  rw [he,he]
  gcongr

omit [Fintype α] in
theorem integral_mono (h : ∀ i∈R, |a i|≤|b i|) :
    integral R a z ≤ integral R b z := by
  induction R using Finset.induction_on generalizing z with
  | empty => simp [integral,signed]
  | @insert i R hi ih =>
    rw [integral_insert hi,integral_insert hi]
    have ht (j) (hj : j∈R) := h j (mem_insert_of_mem hj)
    exact (add_le_add (ih (z:=z-a i) ht) (ih (z:=z+a i) ht)).trans
      (integral_pair (h i (mem_insert_self _ _)))

omit [Fintype α] in
theorem integral_lift (R U : Finset α) (h : Disjoint R U) :
    ∑ T∈(U∪R).powerset, |signed R a T|=2^U.card * integral R a 0 := by
  induction U using Finset.induction_on with
  | empty => simp [integral]
  | @insert i U hi ih =>
    have hh : Disjoint R U := h.mono_right (subset_insert _ _)
    have hr : i∉R := fun hx => disjoint_left.mp h hx (mem_insert_self _ _)
    have hne : i∉U∪R := by simp [hi,hr]
    rw [insert_union,card_insert_of_notMem hi,sum_powerset_insert hne]
    simp only [signed_ignore hr,ih hh]
    ring

theorem integral_all (R : Finset α) (a : α → ℤ) :
    ∑ T, |signed R a T|=2^(Fintype.card α-R.card) * integral R a 0 := by
  have hh := integral_lift (a:=a) R (univ\R) (disjoint_sdiff_self_right)
  rw [sdiff_union_of_subset (subset_univ _),card_sdiff_of_subset (subset_univ _),
    card_univ,powerset_univ] at hh
  exact hh

end Codim

end Signed

end Switching

end QGCT.Cycles
