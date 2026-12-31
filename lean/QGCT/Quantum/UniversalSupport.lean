module

public import QGCT.Quantum.UniversalObstruction

/-!
# Every nonempty difference determines a lossless set of observations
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

def changes (p : Program signature n k) (x y : BitString n) :=
  univ.filter fun w => p.trace interpretation x w ≠ p.trace interpretation y w

def Separates (p : Program signature n k) (S : Finset (Wire n k)) :=
  ∀ x y, (∀ w ∈ S, p.trace interpretation x w = p.trace interpretation y w) → x = y

theorem Overlap.decodes (h : Overlap p) (he : x ≠ y) : Separates p (changes p x y) := by
  intro u v hu
  by_contra hv
  obtain ⟨w,h₁,h₂⟩ := h _ _ _ _ he hv
  exact h₂ (hu w (mem_filter.mpr ⟨mem_univ _,h₁⟩))

/-- For each arbitrary partition of the actual wire set, one of its
two parts already distinguishes every input word from every other. -/
theorem overlap_iff (p : Program signature n k) :
    Overlap p ↔ ∀ S, Separates p S ∨ Separates p Sᶜ := by
  constructor
  · intro h S
    by_cases he : Separates p S
    · exact .inl he
    unfold Separates at he
    push Not at he
    obtain ⟨x,y,hxy,hn⟩ := he
    refine .inr ?_
    intro u v hu
    apply h.decodes hn
    intro w hw
    exact hu _ (mem_compl.mpr fun e => (mem_filter.mp hw).2 (hxy _ e))
  intro h x y u v he hu
  by_contra hn
  rcases h (changes p x y) with hd|hd
  · apply hu (hd _ _ _)
    exact fun w hw => by_contra fun e => hn ⟨w,(mem_filter.mp hw).2,e⟩
  apply he (hd _ _ _)
  exact fun w hw => by_contra fun e => mem_compl.mp hw (mem_filter.mpr ⟨mem_univ _,e⟩)

lemma Separates.card {S : Finset (Wire n k)} (h : Separates p S) : n ≤ S.card := by
  let F := fun x : BitString n => fun w : ↥S => p.trace interpretation x w
  have hi : Function.Injective F := fun x y e => h _ _ (fun w hw => congrFun e ⟨w,hw⟩)
  have hc := Fintype.card_le_of_injective F hi
  change Fintype.card (Fin n → Bool) ≤ _ at hc
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Fintype.card_fin] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

theorem Overlap.distance (h : Overlap p) (he : x ≠ y) : n ≤ (changes p x y).card :=
  (h.decodes he).card


end QGCT.Quantum.Universal
