module

public import QGCT.Quantum.UniversalDistance

/-!
# A linear-size systematic family of observations with linear distance
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Universal

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {n m k l d s : ℕ}
    {p : Program signature n k} {q : Program signature n l}
    {r : Program signature n m}
    {X Y Z : Type}

variable {F : X → Signal n} {G : Y → Signal n} {H : Z → Signal n}
    {a b : Signal n} {x y : BitString n}

variable [Fintype X] [Fintype Y] [Fintype Z]

abbrev Width (X : Type) [Fintype X] := Fin (4*Fintype.card X)

lemma base (F : X → Signal n) (hx : Fintype.card X = 1) :
    ∃ G : Width X → Signal n, Build F G (198*Fintype.card X) ∧ Distance F G := by
  let H := Sum.elim F (Sum.elim F (Sum.elim F F))
  have hc : Fintype.card (X ⊕ X ⊕ X ⊕ X) = 4*Fintype.card X := by
    simp only [Fintype.card_sum]
    omega
  let e := (Fintype.equivFinOfCardEq hc).symm
  have hb : Build F H (198*Fintype.card X) := by
    intro k p hp
    refine ⟨k,p,.refl,by omega,?_⟩
    rintro (i|i|i|i) <;> exact hp _
  have hd : Distance F H := by
    intro x y hs
    unfold H
    rw [diff_sum]
    omega
  exact ⟨H ∘ e,hb.sub e,hd.rename e⟩

theorem encoder [DecidableEq X] (F : X → Signal n) (hx : Fintype.card X = 2^k) :
    ∃ G : Width X → Signal n, Build F G (198*Fintype.card X) ∧ Distance F G := by
  induction k generalizing X with
  | zero => exact base F (by simpa using hx)
  | succ k ih =>
    let Y := Fin (2^k)
    let Z := Width Y
    let W := Fin (2*Fintype.card Y)
    have hy : Fintype.card Y = 2^k := Fintype.card_fin _
    have hz : Fintype.card Z = 4*Fintype.card Y := Fintype.card_fin _
    have hw : Fintype.card W = 2*Fintype.card Y := Fintype.card_fin _
    have hn : Fintype.card X = 2*Fintype.card Y := by rw [hy,hx,pow_succ']
    have h₁ : 0 < Fintype.card Y := by rw [hy];positivity
    have h₂ : Fintype.card Z = 2*Fintype.card W := by omega
    obtain ⟨f,hf⟩ := sparse hn h₁
    obtain ⟨g,hg⟩ := sparse h₂ (by omega)
    obtain ⟨H,hb,hd⟩ := ih (project f F) hy
    let D := Sum.elim F (Sum.elim H (project g H))
    have hc : Fintype.card (X ⊕ Z ⊕ W) = 4*Fintype.card X := by
      rw [Fintype.card_sum,Fintype.card_sum]
      omega
    let e := (Fintype.equivFinOfCardEq hc).symm
    have h₃ := joined ((build_project f F hn).trans hb) (build_project g H h₂)
    have h₄ : Build F D (198*Fintype.card X) := h₃.mono (by omega)
    exact ⟨D ∘ e,h₄.sub e,(double_distance hn hz hf hg hd).rename e⟩


end QGCT.Quantum.Universal
