module

public import QGCT.Routing.Witness

/-!
# Simultaneous arithmetic conjugacy for any separating label code
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Routing

open Cslib Matrix FiniteField QGCT.Langlands.Arithmetic QGCT.GeometricComplexity
open QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber
open QGCT.Cycles QGCT.Cycles.Switching
variable {I J A : Type*} [Fintype I] [DecidableEq I]
    (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

def Paired (f g : I → Bool) (U : GL I ℂ) :=
  ∀ γ, U * verifierParameter k p f γ * U⁻¹ = verifierParameter k p g γ

theorem paired_iff (f g : I → Bool) (U : GL I ℂ) :
    Paired k p f g U ↔ U.val * Phase.matrix f = Phase.matrix g * U.val := by
  unfold Paired
  rw [conjugate_iff_frob k p 2,mul_inv_eq_iff_eq_mul]
  rw [← Units.val_inj,Units.val_mul,Units.val_mul,
    verifierParameter_frob,verifierParameter_frob]

def Joint (e : J ↪ (A → Bool)) (F G : I → J) (U : GL I ℂ) :=
  ∀ a, Paired k p (fun i => e (F i) a) (fun i => e (G i) a) U

theorem joint_iff (e : J ↪ (A → Bool)) (F G : I → J) (U : GL I ℂ) :
    Joint k p e F G U ↔ LabelSupport F G U.val := by
  unfold Joint
  simp only [paired_iff, Phase.matrix]
  constructor
  · intro h i j hu
    apply e.injective
    funext a
    have hx := congrArg (fun M : Matrix I I ℂ => M i j) (h a)
    rw [mul_diagonal,diagonal_mul,mul_comm _ (U.val i j)] at hx
    have he := mul_left_cancel₀ hu hx
    cases hf : e (F j) a <;> cases hg : e (G i) a <;> (first | rfl | norm_num [hf,hg] at he)
  intro h a
  ext i j
  rw [mul_diagonal,diagonal_mul]
  by_cases hh : U.val i j = 0
  · simp [hh]
  simp only [h i j hh,mul_comm]
end QGCT.Routing
