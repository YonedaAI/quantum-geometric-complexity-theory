module

public import QGCT.Quantum.CounterSlice

/-!
# Exact agreement on every mixture with at most one changed pair split
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Counter

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Token QGCT.Quantum.Token.Node

variable {m : ℕ} {I P : Type} {X Y : I → P → Bool}
    {σ τ : Perm P} {u v : Node I P}

open scoped Classical

variable [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P]

variable (g : Node I P ≃ Fin m) (hσ : σ.IsCycleOn Set.univ) (D : Finset (Fin (m*m)))
    (x y : I × P → Bool)

omit [DecidableEq I] [DecidableEq P] [Fintype I] [Fintype P] in
lemma ordinary (i : I × P) (h : x i = y i ∨ ¬Token.Split g σ D i) :
    digitsAt (take D (first g) (positive x) (positive y))
      (take D (second g σ) (negative x) (negative y)) i = 1 := by
  rcases i with ⟨i,p⟩
  simp only [Token.Split,not_not] at h
  simp only [digitsAt,take,positive,negative]
  by_cases h₁ : first g (i,p) ∈ D <;> by_cases h₂ : second g σ (i,p) ∈ D <;>
    cases hx : x (i,p) <;> cases hy : y (i,p) <;> simp_all

include hσ in
theorem one_cross (i : I × P)
    (h : ∀ j, x j ≠ y j → Token.Split g σ D j → j = i) :
    accepts (mark I P) (mix D (diagonal g σ x) (diagonal g σ y)) =
      directedHamiltonian m (mix D (diagonal g σ x) (diagonal g σ y)) := by
  unfold diagonal
  rw [merged]
  apply one_exception g hσ i
  intro j hn
  exact ordinary g D x y j (or_iff_not_imp_left.mpr fun he e => hn (h _ he e))

lemma rejects :
    accepts (mark I P) (diagonal g σ x) = false := by
  have he (j) : digitsAt (positive x) (negative x) j = 1 := by
    simp only [digitsAt,positive,negative,Prod.mk.eta]
    cases x j <;> rfl
  rw [accepts,diagonal,table_count,mark]
  simp only [he,sum_const,card_univ,smul_eq_mul,mul_one,decide_eq_false_iff_not]
  omega

end QGCT.Quantum.Counter
