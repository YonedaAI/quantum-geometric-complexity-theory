module

public import QGCT.Generation.Pair

/-!
# Which logical observables can be reconstructed on a boundary region?
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Holography

open Matrix
open scoped ComplexConjugate
variable {I A E : Type*} [Fintype I] [Fintype A]
variable {V : E → Matrix A I ℂ} {X Y : Matrix I I ℂ}

/-- Write a bipartite encoding as one matrix per basis vector of the erased
region. The *same* boundary operation must act correctly on every slice. -/
def Lifts (V : E → Matrix A I ℂ) (X : Matrix I I ℂ) : Prop :=
  ∃ B : Matrix A A ℂ, ∀ e, B * V e = V e * X

theorem Lifts.mul (hx : Lifts V X) (hy : Lifts V Y) : Lifts V (X * Y) := by
  obtain ⟨B,hb⟩ := hx
  obtain ⟨C,hc⟩ := hy
  exact ⟨B*C,fun e => by rw [Matrix.mul_assoc,hc,←Matrix.mul_assoc,hb,Matrix.mul_assoc]⟩

theorem Lifts.smul (hx : Lifts V X) (a : ℂ) : Lifts V (a • X) := by
  obtain ⟨B,hb⟩ := hx
  exact ⟨a • B,fun e => by rw [Matrix.smul_mul,hb,Matrix.mul_smul]⟩

theorem lifts_sum {J : Type*} [Fintype J] (f : J → Matrix I I ℂ)
    (h : ∀ j, Lifts V (f j)) : Lifts V (∑ j, f j) := by
  unfold Lifts at h
  choose B hb using h
  refine ⟨∑ j, B j,fun e => ?_⟩
  rw [Matrix.sum_mul,Matrix.mul_sum]
  exact sum_congr rfl (fun j _ => hb j e)

variable [DecidableEq I]

def ReadsLabels (V : E → Matrix A I ℂ) : Prop := ∀ i, Lifts V (Matrix.single i i 1)

def Reconstructs (V : E → Matrix A I ℂ) : Prop := ∀ X, Lifts V X

/-- An entry of a mixed observable transports one label into another. -/
theorem ReadsLabels.edge (hp : ReadsLabels V) (hx : Lifts V X) {i j : I} (h : X i j ≠ 0)
    (a : ℂ) : Lifts V (Matrix.single i j a) := by
  have he := (((hp i).mul hx).mul (hp j)).smul (a / X i j)
  rwa [single_mul_mul_single,one_mul,mul_one,Matrix.smul_single,smul_eq_mul,div_mul_cancel₀ _ h] at he

theorem coherent (hp : ReadsLabels V) (hx : Lifts V X) (h : ∀ i j, X i j ≠ 0) :
    Reconstructs V := by
  intro M
  rw [matrix_eq_sum_single M]
  refine lifts_sum _ fun i => lifts_sum _ fun j => ?_
  exact hp.edge hx (h i j) _
end QGCT.Holography
