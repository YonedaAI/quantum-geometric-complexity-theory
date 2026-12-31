module

public import QGCT.Masking.QueryReflection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The planar action, including degenerate endpoint angles

For a unit initial vector x and an involution R with real coefficient
cos θ along x, reflection in x after R rotates the generated plane.
An orthogonal direction may be chosen as zero at the endpoints.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum

namespace Coherent

open Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y : H} {R : Gate H} {θ : ℝ}

def axis (x : H) (R : Gate H) (θ : ℝ) : H :=
  (sin θ:ℂ)⁻¹ • (-residual x (R x))

theorem axis_orthogonal (hx : ‖x‖ = 1) (R : Gate H) (θ : ℝ) :
    inner ℂ x (axis x R θ) = 0 := by
  rw [axis,inner_smul_right,inner_neg_right,inner_residual_zero _ _ hx]
  simp

theorem axis_component (hx : ‖x‖ = 1) (he : inner ℂ x (R x) = (cos θ:ℂ)) :
    (sin θ:ℂ) • axis x R θ = (cos θ:ℂ) • x - R x := by
  have hh : (sin θ:ℂ) • axis x R θ = -residual x (R x) := by
    by_cases h : sin θ = 0
    · have hr := residual_sq x (R x) hx
      rw [R.norm_map,hx,he,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hr
      have hz : residual x (R x) = 0 := by
        apply norm_eq_zero.mp
        have ht := sin_sq_add_cos_sq θ
        rw [h] at ht
        nlinarith
      simp [hz,h]
    rw [axis,smul_inv_smul₀ (by exact_mod_cast h : (sin θ:ℂ) ≠ 0)]
  rw [hh,QGCT.Quantum.residual,he,neg_sub]

theorem rotate_x (hx : ‖x‖ = 1) (he : inner ℂ x (R x) = (cos θ:ℂ)) :
    rotate x R x = (cos θ:ℂ) • x + (sin θ:ℂ) • axis x R θ := by
  rw [rotate,LinearIsometryEquiv.trans_apply,ray_formula hx,he,axis_component hx he]
  abel

theorem rotate_axis (hx : ‖x‖ = 1) (hr : Function.Involutive R)
    (he : inner ℂ x (R x) = (cos θ:ℂ)) :
    rotate x R (axis x R θ) = -(sin θ:ℂ) • x + (cos θ:ℂ) • axis x R θ := by
  by_cases h : sin θ = 0
  · simp [axis,h]
  have ht : (sin θ:ℂ)^2 + (cos θ:ℂ)^2 = 1 := by exact_mod_cast sin_sq_add_cos_sq θ
  have hy : rotate x R (R x) = x := by
    rw [rotate,LinearIsometryEquiv.trans_apply,hr,ray_fixed hx]
  apply smul_right_injective H (by exact_mod_cast h : (sin θ:ℂ) ≠ 0)
  dsimp only
  rw [← map_smul,axis_component hx he,map_sub,map_smul,hy,rotate_x hx he]
  calc
    _ = ((cos θ:ℂ)^2 - 1) • x + ((sin θ:ℂ)*(cos θ:ℂ)) • axis x R θ := by module
    _ = _ := by
      rw [show (cos θ:ℂ)^2-1 = -(sin θ:ℂ)^2 by linear_combination ht]
      module

def turns (x : H) (R : Gate H) : ℕ → H
  | 0 => x
  | j+1 => rotate x R (turns x R j)

theorem turns_norm (hx : ‖x‖ = 1) (R : Gate H) (j : ℕ) : ‖turns x R j‖ = 1 := by
  induction j with
  | zero => exact hx
  | succ j ih => rw [turns,LinearIsometryEquiv.norm_map,ih]

theorem turns_formula (hx : ‖x‖ = 1) (hr : Function.Involutive R)
    (he : inner ℂ x (R x) = (cos θ:ℂ)) (j : ℕ) :
    turns x R j = (cos (j*θ):ℂ) • x + (sin (j*θ):ℂ) • axis x R θ := by
  induction j with
  | zero => simp [turns]
  | succ j ih =>
    rw [turns,ih,map_add,map_smul,map_smul,rotate_x hx he,rotate_axis hx hr he,Nat.cast_succ,
      add_mul,one_mul,cos_add,sin_add]
    push_cast
    module

theorem turns_inner (hx : ‖x‖ = 1) (hr : Function.Involutive R)
    (he : inner ℂ x (R x) = (cos θ:ℂ)) (j : ℕ) :
    inner ℂ x (turns x R j) = (cos (j*θ):ℂ) := by
  rw [turns_formula hx hr he,inner_add_right,inner_smul_right,inner_smul_right,
    axis_orthogonal hx,inner_self_eq_norm_sq_to_K,hx]
  simp

end Coherent

end QGCT.Masking
