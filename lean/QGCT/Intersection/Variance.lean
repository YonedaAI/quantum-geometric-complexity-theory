module

public import QGCT.Intersection.Differences

/-!
# Sum of squared one-coordinate variations is at most the common rank
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Intersection

open Contextual

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {P Q D M S : End 𝕜 H} {δ η : ℝ}

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty J] [DecidableEq I]

variable (f : (I → J) → End 𝕜 H)

def first (x : I → J) := ∑ i, variation f i (x i)

def variance (i : I) := 𝔼 a, tr (variation f i a * variation f i a)

theorem captured :
    (𝔼 x, tr (first f x * f x)) = ∑ i, variance f i := by
  simp only [first,sum_mul,tr_sum,Finset.expect_sum_comm,conditional_inner,variance]

theorem first_size :
    (𝔼 x : I → J, tr (first f x * first f x)) = ∑ i, variance f i := by
  simp only [first,sum_mul,Finset.mul_sum,tr_sum,Finset.expect_sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · exact one_average i (fun a => tr (variation f i a * variation f i a))
  · exact fun j _ h => orthogonal f (Ne.symm h)
  · simp

omit [Nonempty J] in
theorem first_symm (hf : ∀ x, (f x).IsSymmetric) (x : I → J) :
    (first f x).IsSymmetric := by
  intro u v
  simp only [first,LinearMap.sum_apply,sum_inner,inner_sum]
  exact sum_congr rfl fun _ _ => variation_symm f hf _ _ u v

theorem total_variance [FiniteDimensional 𝕜 H] {c : ℝ}
    (hf : ∀ x, (f x).IsSymmetricProjection) (hc : ∀ x, tr (f x) = c) :
    ∑ i, variance f i ≤ c := by
  have hu (x : I → J) : 2*tr (first f x * f x) ≤ tr (first f x * first f x) + c := by
    have hs := (first_symm f (fun z => (hf z).isSymmetric) x).sub (hf x).isSymmetric
    have ha := tr_energy hs
    rw [sub_mul,mul_sub,mul_sub,tr_sub,tr_sub,tr_sub,(hf x).isIdempotentElem.eq,hc,
      tr_comm (f x)] at ha
    linarith only [ha]
  have h := Finset.expect_le_expect (s:=univ) fun x _ => hu x
  rw [← Finset.mul_expect,expect_add_distrib,captured,first_size,Fintype.expect_const] at h
  linarith only [h]
end QGCT.Intersection
