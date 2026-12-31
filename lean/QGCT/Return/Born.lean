module

public import QGCT.Return.Witness
public import QGCT.Return.Walk

/-!
# An exact Born probability at a single prepared input state
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Return

open Cslib Matrix QGCT.GeometricComplexity QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber
open QGCT.Cycles QGCT.Cycles.Switching
variable {I X α : Type*} [Fintype I] [DecidableEq I]
variable {A : Matrix I I ℂ} {n : ℕ}

def atState (A : Matrix I I ℂ) (i : I) := ‖A i i‖^2

theorem unitary_power (h : Aᴴ * A = 1) (j : ℕ) :
    (A^j)ᴴ * A^j = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc ((A^j)ᴴ),ih,Matrix.one_mul,h]

theorem normalized (h : Aᴴ * A = 1) (i : I) :
    ∑ j, ‖A j i‖^2 = 1 := by
  have hh := congrArg (fun M : Matrix I I ℂ => M i i) h
  have he : ∑ j, star (A j i) * A j i = 1 := by
    simpa only [Matrix.mul_apply,conjTranspose_apply,Matrix.one_apply_eq] using hh
  have hc := congrArg Complex.re he
  simp only [Complex.sq_norm,Complex.normSq_apply]
  simpa [Complex.mul_re] using hc

theorem atState_le (h : Aᴴ * A = 1) (i : I) : atState A i ≤ 1 :=
  le_trans (single_le_sum (f:=fun j => ‖A j i‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)) (normalized h i).le

variable [Fintype X] [DecidableEq X]
    {D : Network α X} {s z : X} {S : Set α}

theorem opened (h : z ∈ reach S D {s}) :
    ∃ σ : Equiv.Perm (Sites D z), Respects D s z S (basisPerm ℂ σ) ∧
      (basisPerm ℂ σ).val ^ lap D z = 1 := by
  obtain ⟨σ,hs,g,hg,hi⟩ := (bridge_route h).conserves (exchange_involutive s)
  exact ⟨σ.symm,supported hs,perm_clock σ (regular σ g hs hg hi)⟩

def probabilities (D : Network α X) (s z : X) (S : Set α) :=
  {p : ℝ | ∃ U : GL (Sites D z) ℂ, Respects D s z S U ∧ U.valᴴ * U.val = 1 ∧
    atState (U.val ^ lap D z) (0,some s) = p}

theorem best_state (D : Network α X) (s z : X) (S : Set α) :
    IsGreatest (probabilities D s z S) (if z ∈ reach S D {s} then 1 else 0) := by
  split
  · rename_i h
    obtain ⟨σ,hs,hp⟩ := opened h
    refine ⟨⟨_,hs,unitary_basis σ,?_⟩,?_⟩
    · rw [hp];simp [atState]
    rintro _ ⟨U,_,hu,rfl⟩
    exact atState_le (unitary_power hu _) _
  rename_i h
  obtain ⟨σ,hs,_⟩ := realizes D s z S
  refine ⟨⟨_,hs,unitary_basis σ,?_⟩,?_⟩
  · rw [atState,blocked h hs];simp
  rintro _ ⟨U,hr,_,rfl⟩
  simp [atState,blocked h hr]
end QGCT.Return
