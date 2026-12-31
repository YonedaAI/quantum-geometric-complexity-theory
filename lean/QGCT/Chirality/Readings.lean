module

public import QGCT.Chirality.Sign

/-!
# Single-sided rotation data control the entire signed form
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Rotor QGCT.Resolution

namespace QGCT.Chirality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {A : Experiment E} {B : Experiment F} {x : E} {y : F} {K : ℕ} {ε : ℝ}

def Samples (A : Experiment E) (B : Experiment F) (x : E) (y : F) (K : ℕ) (ε : ℝ) :=
  ∀ j ≤ K, ‖⟪x,run A x (turn j)⟫_ℂ - ⟪y,run B y (turn j)⟫_ℂ‖ ≤ ε

theorem Samples.shift (h : Samples A B x y K ε) {i j : ℕ} (hi : i ≤ K) (hj : j ≤ K) :
    ‖⟪run A x (turn i),run A x (turn j)⟫_ℂ -
      ⟪run B y (turn i),run B y (turn j)⟫_ℂ‖ ≤ ε := by
  induction i generalizing j with
  | zero => exact h j hj
  | succ i ih =>
    cases j with
    | zero =>
      rw [← Complex.norm_conj,map_sub,inner_conj_symm,inner_conj_symm]
      exact h _ hi
    | succ j =>
      change ‖⟪motion A _,motion A _⟫_ℂ - ⟪motion B _,motion B _⟫_ℂ‖ ≤ _
      rw [(motion A).inner_map_map,(motion B).inner_map_map]
      exact ih (by omega) (by omega)

def packet (A : Experiment E) (x : E) (c : Fin K → ℂ) :=
  ∑ m, c m • run A x (turn m.val)

theorem expand (A : Experiment E) (x : E) (c : Fin K → ℂ) :
    ⟪packet A x c,motion A (packet A x c)⟫_ℂ =
      ∑ i, ∑ j, conj (c i) * (c j *
        ⟪run A x (turn i.val),run A x (turn (j.val+1))⟫_ℂ) := by
  rw [packet,sum_inner]
  simp only [map_sum,map_smul,inner_sum,inner_smul_left,inner_smul_right]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Samples.form (h : Samples A B x y K ε) (c : Fin K → ℂ) :
    current A (packet A x c) - current B (packet B y c) ≤ (∑ j, ‖c j‖)^2 * ε := by
  rw [current,current,← Complex.sub_im]
  apply (Complex.im_le_norm _).trans
  rw [expand,expand,← sum_sub_distrib,sq,sum_mul,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sum_sub_distrib,mul_sum,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← mul_sub,← mul_sub,norm_mul,Complex.norm_conj,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.shift i.isLt.le (Nat.succ_le_of_lt j.isLt))
    (by positivity)

end QGCT.Chirality
