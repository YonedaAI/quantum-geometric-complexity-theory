module

public import QGCT.Intersection.Average

/-!
# Exchange of a coordinate with an independent uniform draw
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

def swapAt (i : I) (z : J × (I → J)) : J × (I → J) :=
  (z.2 i, Function.update z.2 i z.1)

omit [Fintype I] [Fintype J] [Nonempty J] in
theorem swap_inv (i : I) : Function.Involutive (swapAt (J:=J) i) := by
  rintro ⟨a,x⟩
  simp [swapAt]

theorem pin_average (i : I) (f : (I → J) → ℝ) :
    (𝔼 x, f x) = 𝔼 a : J, 𝔼 x : I → J, f (Function.update x i a) := by
  have he := Fintype.expect_equiv ((swap_inv (J:=J) i).toPerm _)
    (fun z => f z.2) (fun z => f (Function.update z.2 i z.1))
    (fun z => congrArg (fun w => f w.2) (swap_inv i z).symm)
  rw [← univ_product_univ, expect_product,expect_product] at he
  simpa only [Fintype.expect_const] using he

theorem one_average (i : I) (f : J → ℝ) : (𝔼 x : I → J, f (x i)) = 𝔼 a, f a := by
  rw [pin_average i]
  simp only [Function.update_self,Fintype.expect_const]

theorem distinct_average {i j : I} (h : j ≠ i) (f : J → J → ℝ) :
    (𝔼 x : I → J, f (x i) (x j)) = 𝔼 a, 𝔼 b, f a b := by
  rw [pin_average i]
  simp only [Function.update_self,Function.update_of_ne h]
  exact expect_congr rfl fun a _ => one_average j (f a)
end QGCT.Intersection
