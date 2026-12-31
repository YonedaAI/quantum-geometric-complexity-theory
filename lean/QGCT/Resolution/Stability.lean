module

public import QGCT.Resolution.Pass

/-!
# Spectral filtering does not amplify entrywise table errors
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

variable (z : Circle) {K : ℕ} {ε : ℝ}

theorem right {u : E} {v : F} {x : ℕ → E} {y : ℕ → F} (hK : 0 < K)
    (h : ∀ j < K, ‖⟪u,x j⟫_ℂ - ⟪v,y j⟫_ℂ‖ ≤ ε) :
    ‖⟪u,blend z K x⟫_ℂ - ⟪v,blend z K y⟫_ℂ‖ ≤ ε := by
  simp only [blend,inner_smul_right,inner_sum,← mul_sub,← sum_sub_distrib]
  rw [norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity : (0:ℝ) < K)]
  refine (norm_sum_le_of_le _ (n := fun _ => ε) ?_).trans (by simp)
  intro j hj
  rw [norm_mul,unit,one_mul]
  exact h _ (mem_range.mp hj)

theorem left {u : E} {v : F} {x : ℕ → E} {y : ℕ → F} (hK : 0 < K)
    (h : ∀ j < K, ‖⟪x j,u⟫_ℂ - ⟪y j,v⟫_ℂ‖ ≤ ε) :
    ‖⟪blend z K x,u⟫_ℂ - ⟪blend z K y,v⟫_ℂ‖ ≤ ε := by
  rw [← Complex.norm_conj,map_sub,inner_conj_symm,inner_conj_symm]
  apply right z hK
  intro j hj
  rw [← Complex.norm_conj,map_sub,inner_conj_symm,inner_conj_symm]
  exact h j hj

def Close (A : Experiment E) (B : Experiment F) (x : E) (y : F) (ε : ℝ) (N : ℕ) :=
  ∀ w : List Bool, w.length ≤ N → ‖⟪x,run A x w⟫_ℂ - ⟪y,run B y w⟫_ℂ‖ ≤ ε

open QGCT.Tomography

variable {A : Experiment E} {B : Experiment F} {x : E} {y : F} {N : ℕ}

theorem Close.filter (hK : 0 < K) (h : Close A B x y ε (N + 4*K)) :
    Close A B (select A z K x) (select B z K y) ε N := by
  intro w hw
  rw [← path_apply,← path_apply,select,select,linear,linear]
  apply left z hK
  intro j hj
  apply right z hK
  intro l hl
  rw [path_apply,path_apply,← run_append,← run_append,move_left,move_left]
  apply h
  rw [List.length_append,List.length_reverse,List.length_append,length,length]
  omega

theorem Close.energy (h : Close A B x y ε N) : ‖x‖^2 ≤ ‖y‖^2 + ε := by
  have hh := h [] (Nat.zero_le _)
  rw [run,run,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hh
  norm_cast at hh
  rw [← sub_le_iff_le_add']
  exact le_trans (le_abs_self _) hh

theorem Close.repeated (hK : 0 < K) (m : ℕ) (h : Close A B x y ε (4*K*m)) :
    ‖cascade A z K x m‖^2 ≤ ‖cascade B z K y m‖^2 + ε := by
  suffices Close A B (cascade A z K x m) (cascade B z K y m) ε 0 from this.energy
  have hh (n : ℕ) (k : ℕ) (ht : Close A B x y ε (k + 4*K*n)) :
      Close A B (cascade A z K x n) (cascade B z K y n) ε k := by
    induction n generalizing k with
    | zero => simpa [cascade] using ht
    | succ n ih =>
      rw [Nat.mul_succ,← add_assoc,add_right_comm] at ht
      exact (ih _ ht).filter z hK
  exact hh m 0 (by rwa [zero_add])

end QGCT.Resolution
