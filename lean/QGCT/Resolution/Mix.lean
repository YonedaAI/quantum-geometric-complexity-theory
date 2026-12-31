module

public import QGCT.Resolution.Arc

/-!
# Three weighted pulses of unit total variation
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Rotor

namespace QGCT.Resolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable (z : Circle) (m : ℕ) (c : ℝ)

def mix (x : ℕ → E) :=
  (↑(2+c):ℂ)⁻¹ • (x 0 + ((c:ℂ) * weight z m) • x m + weight z (2*m) • x (2*m))

theorem mix_linear (f : E →ₗ[ℂ] F) (x : ℕ → E) :
    f (mix z m c x) = mix z m c (fun n => f (x n)) := by
  simp only [mix,map_smul,map_add]

variable {c} {ε : ℝ}

theorem mix_right {u : E} {v : F} {x : ℕ → E} {y : ℕ → F} (hc : 0 ≤ c)
    (h : ∀ j ≤ 2*m, ‖⟪u,x j⟫_ℂ - ⟪v,y j⟫_ℂ‖ ≤ ε) :
    ‖⟪u,mix z m c x⟫_ℂ - ⟪v,mix z m c y⟫_ℂ‖ ≤ ε := by
  simp only [mix,inner_smul_right,inner_add_right,← mul_sub,
    add_sub_add_comm,← mul_sub]
  have hd : 0 < 2+c := by linarith
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,inv_mul_le_iff₀ hd]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,unit,unit,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hc,mul_one,one_mul]
  linarith [h 0 (by omega),mul_le_mul_of_nonneg_left (h m (by omega)) hc,h (2*m) le_rfl]

theorem mix_left {u : E} {v : F} {x : ℕ → E} {y : ℕ → F} (hc : 0 ≤ c)
    (h : ∀ j ≤ 2*m, ‖⟪x j,u⟫_ℂ - ⟪y j,v⟫_ℂ‖ ≤ ε) :
    ‖⟪mix z m c x,u⟫_ℂ - ⟪mix z m c y,v⟫_ℂ‖ ≤ ε := by
  rw [← Complex.norm_conj,map_sub,inner_conj_symm,inner_conj_symm]
  apply mix_right z m hc
  intro j hj
  rw [← Complex.norm_conj,map_sub,inner_conj_symm,inner_conj_symm]
  exact h j hj

open QGCT.Tomography

def notch (A : Experiment E) (z : Circle) (m : ℕ) (c : ℝ) (x : E) :=
  mix z m c (fun j => run A x (turn j))

theorem Close.notch {A : Experiment E} {B : Experiment F} {x : E} {y : F} {N : ℕ}
    (hc : 0 ≤ c) (h : Close A B x y ε (N + 8*m)) :
    Close A B (Resolution.notch A z m c x) (Resolution.notch B z m c y) ε N := by
  intro w hw
  rw [← path_apply,← path_apply,Resolution.notch,Resolution.notch,mix_linear,mix_linear]
  apply mix_left z m hc
  intro j hj
  apply mix_right z m hc
  intro l hl
  rw [path_apply,path_apply,← run_append,← run_append,move_left,move_left]
  apply h
  rw [List.length_append,List.length_reverse,List.length_append,length,length]
  omega

end QGCT.Resolution
