module

public import QGCT.Intersection.Sampling

/-!
# Orthogonality of centered one-coordinate means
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

def pinned (i : I) (a : J) := bary fun x : I → J => f (Function.update x i a)

def variation (i : I) (a : J) := pinned f i a - bary f

omit [Nonempty J] in
theorem pinned_symm (hf : ∀ x, (f x).IsSymmetric) (i : I) (a : J) :
    (pinned f i a).IsSymmetric :=
  bary_symm fun _ => hf _

omit [Nonempty J] in
theorem variation_symm (hf : ∀ x, (f x).IsSymmetric) (i : I) (a : J) :
    (variation f i a).IsSymmetric :=
  (pinned_symm f hf i a).sub (bary_symm hf)

theorem mean_zero (i : I) (A : End 𝕜 H) : (𝔼 a, tr (variation f i a * A)) = 0 := by
  simp only [variation,pinned,sub_mul,tr_sub,bary_left,tr_bary,expect_sub_distrib,
    Fintype.expect_const]
  exact sub_eq_zero.mpr (pin_average i (fun x => tr (f x * A))).symm

theorem orthogonal {i j : I} (h : j ≠ i) :
    (𝔼 x : I → J, tr (variation f i (x i) * variation f j (x j))) = 0 := by
  rw [distinct_average h (fun a b => tr (variation f i a * variation f j b)),expect_comm]
  simp only [mean_zero,Fintype.expect_const]

theorem conditional_inner (i : I) :
    (𝔼 x, tr (variation f i (x i) * f x)) =
      𝔼 a, tr (variation f i a * variation f i a) := by
  rw [pin_average i]
  simp only [Function.update_self]
  have he (a : J) :
      tr (variation f i a * variation f i a) =
      (𝔼 x : I → J, tr (variation f i a * f (Function.update x i a))) -
        tr (variation f i a * bary f) := by
    conv => lhs; arg 1; rhs; rw [variation,pinned]
    rw [mul_sub,tr_sub,bary_right,tr_bary]
  simp only [he,expect_sub_distrib,mean_zero,sub_zero]
end QGCT.Intersection
