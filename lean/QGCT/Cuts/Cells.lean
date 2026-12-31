module

public import QGCT.Cuts.Thin

/-!
# The four frequencies of a pair of binary readings
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

variable {X : Type*} [DecidableEq X] {U M B D : Finset X} {x : X}
variable {F : Finset (Finset X)} {v : Finset X → ℝ} {δ : ℝ}

abbrev Cell := Bool × Bool

def fiber (U : Finset X) (p : X → Cell) (c : Cell) :=
  U.filter fun y => p y = c

def Balanced (U : Finset X) (p : X → Cell) :=
  ∀ c, 7*(fiber U p c).card < 2*U.card

theorem thin_pair {a b : Cell} {p : X → Cell} (h : Balanced U p) (hb : B ⊆ U)
    (he : ∀ y ∈ B, p y = a ∨ p y = b) : 7*B.card < 4*U.card := by
  have ht : B ⊆ fiber U p a ∪ fiber U p b := by
    intro y hy
    rcases he y hy with ha|ha
    · exact mem_union_left _ (mem_filter.mpr ⟨hb hy,ha⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hb hy,ha⟩)
  have hu := (card_le_card ht).trans (card_union_le _ _)
  linarith only [hu,h a,h b]

theorem within {p : X → Cell} {a : Bool} (h : Balanced U p) (hb : B ⊆ U) (hd : D ⊆ U)
    (h₁ : ∀ y ∈ U, y ∈ B ↔ (p y).1 = true)
    (h₂ : ∀ y ∈ U, y ∈ D ↔ (p y).2 = a) : Typical U B D := by
  have fm (Y : Finset X) (c : Bool) (hy : Y ⊆ U) (he : ∀ y ∈ Y, (p y).1 = c) :
      7*Y.card < 4*U.card := by
    refine thin_pair (a := (c,true)) (b := (c,false)) h hy (fun y hz => ?_)
    cases hh : (p y).2
    · exact Or.inr (Prod.ext (he y hz) hh)
    exact Or.inl (Prod.ext (he y hz) hh)
  refine ⟨?_,fm B true hb (fun y hy => (h₁ y (hb hy)).mp hy),?_,?_⟩
  · have hh : 7*(U \ B).card < 4*U.card := by
      refine fm _ false sdiff_subset (fun y hy => ?_)
      obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
      exact Bool.eq_false_iff.mpr (fun ht => hn ((h₁ y hy).mpr ht))
    rw [card_sdiff_of_subset hb] at hh
    omega
  · refine thin_pair (a := (true,a)) (b := (false,a)) h hd (fun y hy => ?_)
    have he := (h₂ y (hd hy)).mp hy
    cases hh : (p y).1
    · exact Or.inr (Prod.ext hh he)
    exact Or.inl (Prod.ext hh he)
  have ht : B ∩ D ⊆ fiber U p (true,a) := by
    intro y hy
    obtain ⟨hy,hz⟩ := mem_inter.mp hy
    exact mem_filter.mpr ⟨hb hy,Prod.ext ((h₁ y (hb hy)).mp hy) ((h₂ y (hb hy)).mp hz)⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card ht)) (h _)

end QGCT.Cuts
