module

public import QGCT.Factorization.Balance
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Uniform finite means and the cost of centering
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Contrast

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {T U : Type*} [Fintype T] [Fintype U]

def avg (f : T → ℝ) : ℝ := (Fintype.card T:ℝ)⁻¹ * ∑ i, f i
def center (x : T → H) : H := (Fintype.card T:ℝ)⁻¹ • ∑ i, x i
def power (x : T → H) := avg fun i => ‖x i‖^2
def variance (x : T → H) := power x - ‖center x‖^2

theorem avg_const [Nonempty T] (a : ℝ) : avg (fun _ : T => a) = a := by
  have hp : 0 < (Fintype.card T:ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [avg,sum_const,card_univ,nsmul_eq_mul,←mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]

theorem avg_mono {f g : T → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (by positivity)

theorem avg_add (f g : T → ℝ) :
    avg (fun i => f i+g i) = avg f + avg g := by simp [avg,sum_add_distrib,mul_add]

theorem avg_sub (f g : T → ℝ) :
    avg (fun i => f i-g i) = avg f - avg g := by simp [avg,sum_sub_distrib,mul_sub]

theorem avg_inner (x : T → H) (y : U → H) :
    avg (fun i => avg fun j => ⟪x i,y j⟫) = ⟪center x, center y⟫ := by
  unfold avg center
  rw [real_inner_smul_left,sum_inner]
  simp only [real_inner_smul_right,inner_sum]

theorem centered [Nonempty T] (x : T → H) :
    avg (fun i => ‖x i-center x‖^2) = variance x := by
  have he : avg (fun i => 2 * ⟪x i,center x⟫) = 2 * ‖center x‖^2 := by
    rw [←real_inner_self_eq_norm_sq]
    generalize hx : center x = c
    have hh : avg (fun i => ⟪x i,c⟫) = ⟪c,c⟫ := by
      conv_rhs => lhs; rw [←hx]
      rw [center,real_inner_smul_left,sum_inner]
      rfl
    rw [←hh,avg,avg,←Finset.mul_sum]
    ring
  simp only [norm_sub_sq_real, avg_add,avg_sub,avg_const,he]
  unfold variance power
  ring

theorem var_nonneg [Nonempty T] (x : T → H) : 0 ≤ variance x := by
  rw [←centered]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

theorem var_le (x : T → H) : variance x ≤ power x := sub_le_self _ (sq_nonneg _)
end QGCT.Contrast
