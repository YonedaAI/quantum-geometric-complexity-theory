module

public import QGCT.Quantum.UniversalBucket

/-!
# Systematic recursion retaining a positive relative distance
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

def Distance (F : X → Signal n) (G : Y → Signal n) :=
  ∀ x y, 0 < (diff F x y).card → Fintype.card X ≤ 2000*(diff G x y).card

lemma diff_sum (F : X → Signal n) (G : Y → Signal n) (x y) :
    (diff (Sum.elim F G) x y).card = (diff F x y).card + (diff G x y).card := by
  simp only [diff,card_filter,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rfl

lemma Distance.rename (h : Distance F G) (e : Z ≃ Y) : Distance F (G ∘ e) := by
  intro x y hs
  have he : (diff (G ∘ e) x y).card = (diff G x y).card := by
    unfold diff
    rw [card_filter,card_filter]
    exact Equiv.sum_comp e (fun i => if G i x ≠ G i y then 1 else 0)
  rw [he]
  exact h _ _ hs

variable {W : Type} [Fintype W] [DecidableEq Y] [DecidableEq W]
    {f : Stubs X → Y} {g : Stubs Z → W}

lemma double_distance (hn : Fintype.card X = 2*Fintype.card Y)
    (hz : Fintype.card Z = 4*Fintype.card Y)
    (hf : Expands f) (hg : Expands g) (hd : Distance (project f F) H) :
    Distance F (Sum.elim F (Sum.elim H (project g H))) := by
  intro x y hs
  rw [diff_sum,diff_sum]
  by_cases h : 2000*(diff F x y).card ≤ Fintype.card X
  · have hp := (hf.detect F x y hs h)
    have h₁ := hd x y (hs.trans_le hp)
    by_cases he : 2000*(diff H x y).card ≤ Fintype.card Z
    · have hu := hg.detect H x y (by omega) he
      omega
    omega
  omega


end QGCT.Quantum.Universal
