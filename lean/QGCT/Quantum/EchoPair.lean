module

public import QGCT.Quantum.EchoSource

/-!
# Fixed paired coordinates for all rejections
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Token QGCT.Quantum.Token.Node

variable {m a b : ℕ} {I P : Type} (g : Node I P ≃ Fin m) (σ : Perm P)
    {x y : I × P → Bool}

open scoped Classical

private lemma changed {U V X Y : I → P → Bool} {u v : Node I P}
    (hx : ∀ i p, u = port p → v = c i → X i p = U i p)
    (hy : ∀ i p, u = d i → v = port (σ p) → Y i p = V i p)
    (h : Token.Arc σ X Y u v) : Token.Arc σ U V u v := by
  cases h with
  | incoming i p h => exact .incoming i p ((hx _ _ rfl rfl).symm.trans h)
  | outgoing i p h => exact .outgoing i p ((hy _ _ rfl rfl).symm.trans h)
  | link p => exact .link p
  | bc i => exact .bc i
  | cb i => exact .cb i
  | cd i => exact .cd i
  | de i => exact .de i
  | ed i => exact .ed i
  | ef i => exact .ef i
  | fe i => exact .fe i
  | bb i j => exact .bb i j
  | fb i j => exact .fb i j
  | bt i => exact .bt i
  | ft i => exact .ft i
  | tf i => exact .tf i

variable (D : Finset (Fin (m*m)))

theorem merged (x x' y y' : I → P → Bool) :
    mix D (matrix g σ x x') (matrix g σ y y') =
      matrix g σ (take D (first g) x y) (take D (second g σ) x' y') := by
  funext k
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨u,rfl⟩ := g.surjective a
  obtain ⟨v,rfl⟩ := g.surjective b
  apply Bool.eq_iff_iff.mpr
  change (if entry g u v ∈ D then matrix g σ x x' (entry g u v)
    else matrix g σ y y' (entry g u v)) = true ↔
      matrix g σ (take D (first g) x y) (take D (second g σ) x' y') (entry g u v) = true
  split
  · rename_i h
    rw [matrix_entry,matrix_entry]
    constructor <;> apply changed
    all_goals rintro i p rfl rfl; unfold take; split <;> first | rfl | contradiction
  · rename_i h
    rw [matrix_entry,matrix_entry]
    constructor <;> apply changed
    all_goals rintro i p rfl rfl; unfold take; split <;> first | rfl | contradiction

def positive (x : I × P → Bool) (i : I) (p : P) := x (i,p)

def negative (x : I × P → Bool) (i : I) (p : P) := !x (i,p)

def diagonal (x : I × P → Bool) := matrix g σ (positive x) (negative x)

lemma first_inj : Function.Injective (first g) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ he
  simp [first,entry] at he
  exact Prod.ext he.2 he.1

lemma second_inj : Function.Injective (second g σ) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ he
  simp [second,entry] at he
  exact Prod.ext he.1 he.2

lemma apart (i j : I × P) : first g i ≠ second g σ j := by simp [first,second,entry]

variable [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P]

def paired (hσ : σ.IsCycleOn Set.univ) : Test (directedHamiltonian m) (I × P) where
  left := first g
  right := second g σ
  row := diagonal g σ
  inj := first_inj g
  rejects x := by
    rw [Bool.eq_false_iff]
    simp [diagonal,matrix_iff _ _ hσ,positive,negative]
  crosses x y j hn D h₁ h₂ := by
    rcases j with ⟨i,p⟩
    simp only [diagonal,merged,matrix_iff _ _ hσ]
    have h : x (i,p) = true ∧ y (i,p) = false ∨ y (i,p) = true ∧ x (i,p) = false := by
      cases hx : x (i,p) <;> cases hy : y (i,p) <;> simp_all
    rcases h with h|h
    · exact Or.inl ⟨i,p,by simp [take,h₁,positive,h],by simp [take,h₂,negative,h]⟩
    exact Or.inr ⟨i,p,by simp [take,h₁,positive,h],by simp [take,h₂,negative,h]⟩

end QGCT.Quantum.Echo
