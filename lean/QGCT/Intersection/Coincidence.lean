module

public import QGCT.Intersection.Sampling

/-!
# Collision counts for independent random transversals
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

variable [DecidableEq J]

def hit (u v : J) : ℝ := if u = v then 1 else 0

def agree (x y : I → J) := ∑ i, hit (x i) (y i)

omit [Fintype J] [Nonempty J] [DecidableEq I] in
theorem agree_pos (x y : I → J) : 0 ≤ agree x y := by
  refine sum_nonneg fun _ _ => ?_
  unfold hit
  split <;> norm_num

omit [Fintype J] [Nonempty J] [DecidableEq I] in
theorem agree_ge {x y : I → J} {i : I} (h : x i = y i) : 1 ≤ agree x y := by
  have he : hit (x i) (y i) = 1 := by simp [hit,h]
  exact he.ge.trans (single_le_sum (f:=fun j => hit (x j) (y j)) (by
    intro j _
    unfold hit
    split <;> norm_num) (mem_univ i))

omit [Fintype I] [Nonempty J] [DecidableEq I] in
theorem hit_mean (a : J) : (𝔼 b, hit a b) = 1 / (Fintype.card J : ℝ) := by
  simp [expect_eq_sum_div_card,hit]

theorem one_hit (i : I) (a : J) :
    (𝔼 x : I → J, hit a (x i)) = 1 / (Fintype.card J : ℝ) :=
  (one_average i (hit a)).trans (hit_mean a)

theorem agree_mean :
    (𝔼 x : I → J, 𝔼 y, agree x y) = (Fintype.card I : ℝ) / (Fintype.card J : ℝ) := by
  simp only [agree,expect_sum_comm,one_hit,Fintype.expect_const]
  simp [div_eq_mul_inv]
end QGCT.Intersection
