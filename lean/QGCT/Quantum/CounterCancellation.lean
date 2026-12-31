module

public import QGCT.Quantum.CounterMixture

/-!
# Two changed pairs suffice for exact cancellation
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

def point (i : I × P) (j : I × P) := decide (j = i)

def firstCut (g : Node I P ≃ Fin m) := univ.image (first g)

omit [DecidableEq I] [DecidableEq P] in
lemma first_cut :
    mix (firstCut g) (diagonal g σ x) (diagonal g σ y) =
      matrix g σ (positive x) (negative y) := by
  unfold diagonal
  rw [merged]
  have hx : take (firstCut g) (first g) (positive x) (positive y) = positive x := by
    funext i p
    exact ite_eq_left (mem_image_of_mem _ (mem_univ (i,p)))
  have hy : take (firstCut g) (second g σ) (negative x) (negative y) = negative y := by
    funext i p
    apply ite_eq_right
    intro h
    obtain ⟨j,_,he⟩ := mem_image.mp h
    exact apart g σ j _ he
  rw [hx,hy]

lemma point_count (i j : I × P) :
    count (matrix g σ (positive (point i)) (negative (point j))) =
      (fixed I P).card + Fintype.card (I × P) := by
  have h₁ : enabled (positive (point i)) = {i} := by ext k; simp [enabled,positive,point]
  have h₂ : enabled (negative (point j)) = {j}ᶜ := by ext k; simp [enabled,negative,point]
  have he : rawCount (positive (point i)) (negative (point j)) =
      (support (positive (point i)) (negative (point j))).card := by
    rw [support,card_filter];rfl
  rw [weight_eq,he,support_card,h₁,h₂,card_compl,card_singleton,card_singleton]
  have := Fintype.card_pos_iff.mpr (show Nonempty (I × P) from ⟨i⟩)
  omega

include hσ in
theorem two_cross (i j : I × P) (hn : i ≠ j) :
    let w := mix (firstCut g) (diagonal g σ (point i)) (diagonal g σ (point j))
    accepts (mark I P) w = false ∧ directedHamiltonian m w = true := by
  dsimp only
  rw [first_cut]
  constructor
  · rw [accepts,point_count,mark,decide_eq_false_iff_not]
    omega
  rw [matrix_iff g σ hσ]
  exact ⟨i.1,i.2,by simp [positive,negative,point,hn]⟩

end QGCT.Quantum.Counter
