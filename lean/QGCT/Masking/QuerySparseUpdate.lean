module

public import QGCT.Masking.QuerySparseInverse

/-!
# Updating an inverse after selecting one weighted column

A direct rank-one inverse identity preserves positivity and evaluates
the increase of the potential. No diagonalization or condition-number
hypothesis is needed.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum
open scoped Classical

namespace Coherent.Sparsify

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A V : Module.End ℂ H} {w : ℝ} {x : H}

def bump (A : Module.End ℂ H) (x : H) (w : ℝ) :=
  A + (w:ℂ) • scaledRankOne x 1

theorem bump_apply (A : Module.End ℂ H) (x y : H) (w : ℝ) :
    bump A x w y = A y + ((w:ℂ)*inner ℂ x y) • x := by
  rw [bump,LinearMap.add_apply,LinearMap.smul_apply]
  have hh : scaledRankOne x 1 y = inner ℂ x y • x := by
    change (((1:ℝ)⁻¹:ℝ):ℂ) • (inner ℂ x y • x) = _
    simp
  rw [hh,mul_smul]

theorem bump_eval (A : Module.End ℂ H) (x y : H) (w : ℝ) :
    prob (bump A x w) y = prob A y + w*‖inner ℂ x y‖^2 := by
  have he := prob_scaledRankOne x 1 y
  rw [div_one,prob] at he
  simp only [bump,prob,LinearMap.add_apply,LinearMap.smul_apply,inner_add_right,inner_smul_right,
    Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,he]

theorem bump_symm (h : A.IsSymmetric) (x : H) (w : ℝ) : (bump A x w).IsSymmetric :=
  h.add (LinearMap.IsSymmetric.smul (Complex.conj_ofReal _) (scaledRankOne_symmetric x 1))

theorem self_real (h : A.IsSymmetric) (x : H) :
    inner ℂ x (A x) = (prob A x:ℂ) := by
  have he := inner_conj_symm (𝕜 := ℂ) x (A x)
  rw [h] at he
  apply Complex.ext
  · rfl
  have hh := congrArg Complex.im he
  simp only [Complex.conj_im] at hh
  rw [Complex.ofReal_im]
  linarith

def fee (V : Module.End ℂ H) (x : H) (w : ℝ) := w/(1-w*prob V x)

theorem update_solve (h : Pair A V) (hw : w * prob V x < 1) (y : H) :
    bump A x (-w) (bump V (V x) (fee V x w) y) = y := by
  have he : (fee V x w:ℂ) * (1 - (w:ℂ)*prob V x) = w := by
    exact_mod_cast (div_mul_cancel₀ w (sub_pos.mpr hw).ne')
  rw [bump_apply,bump_apply,map_add,map_smul,h.solve,h.solve,inner_add_right,
    inner_smul_right,h.symm_inv x y,self_real h.symm_inv]
  rw [add_assoc,← add_smul]
  have hh : (fee V x w:ℂ)*inner ℂ x (V y) + ((-w:ℝ):ℂ) *
      (inner ℂ x (V y) + (fee V x w:ℂ)*inner ℂ x (V y)*(prob V x:ℂ)) = 0 := by
    push_cast
    linear_combination (inner ℂ x (V y)) * he
  rw [hh,zero_smul,add_zero]

theorem Pair.update [FiniteDimensional ℂ H] (h : Pair A V)
    (hw : 0 ≤ w) (hu : w * prob V x < 1) :
    Pair (bump A x (-w)) (bump V (V x) (fee V x w)) := by
  let T := bump A x (-w)
  let Y := bump V (V x) (fee V x w)
  have he : ∀ y, T (Y y) = y := update_solve h hu
  have hi : Function.Injective T := LinearMap.injective_iff_surjective.mpr
    (fun y => ⟨Y y,he y⟩)
  refine ⟨bump_symm h.symm _ _,fun y => ?_,he⟩
  change 0 ≤ prob T y
  rw [reverse_prob (A := Y) (fun z => hi (he _)),bump_eval]
  exact add_nonneg (h.pos_inv _) (mul_nonneg (div_nonneg hw (sub_pos.mpr hu).le) (sq_nonneg _))

end Coherent.Sparsify

end QGCT.Masking
