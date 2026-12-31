module

public import QGCT.Masking.QueryLocalPrice
public import QGCT.Masking.NoisePeriod

/-!
# Families of disjoint translated pairs

For a direction a, each coordinate of a tuple may independently
move along a. Separation means that the resulting coordinate pairs
are disjoint and each contains two distinct addresses.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open scoped Classical

namespace Coherent.Pairs

variable {n k : ℕ}

abbrev Tuple (n k : ℕ) := Fin k → BitString n

def pair (a : BitString n) (x : Tuple n k) (u : Fin k × Bool) :=
  if u.2 then shift a (x u.1) else x u.1

def Separated (a : BitString n) (x : Tuple n k) := Function.Injective (pair a x)

def move (a : BitString n) (e : BitString k) (x : Tuple n k) : Tuple n k :=
  fun i => pair a x (i,e i)

theorem move_twice (a : BitString n) (e : BitString k) : Function.Involutive (move a e) := by
  intro x
  funext i
  cases he : e i <;> simp [move,pair,he]

theorem move_shift (a b : BitString n) (e : BitString k) (x : Tuple n k) :
    move b e (move a e x) = move (shift a b) e x := by
  funext i
  cases he : e i <;> simp [move,pair,he,Noise.shift_assoc,shift_comm b a]

theorem move_none (a : BitString n) (x : Tuple n k) : move a (origin k) x = x := by
  funext i
  simp [move,pair,origin]

theorem Separated.unique {a : BitString n} {x : Tuple n k} (h : Separated a x) (e : BitString k) :
    Function.Injective (move a e x) := by
  intro i j he
  exact congrArg Prod.fst (h (show pair a x (i,e i) = pair a x (j,e j) from he))

theorem Separated.move {a : BitString n} {x : Tuple n k} (h : Separated a x) (e : BitString k) :
    Separated a (Pairs.move a e x) := by
  let f : Fin k × Bool → Fin k × Bool := fun p => (p.1,p.2 ^^ e p.1)
  have hf : Function.Involutive f := by rintro ⟨i,u⟩; simp [f]
  have he : pair a (Pairs.move a e x) = pair a x ∘ f := by
    funext p
    obtain ⟨i,u⟩ := p
    cases u <;> cases hi : e i <;> simp [pair,Pairs.move,f,hi]
  unfold Separated
  rw [he]
  exact Function.Injective.comp h hf.injective

theorem separated_move (a : BitString n) (e : BitString k) (x : Tuple n k) :
    Separated a (move a e x) ↔ Separated a x :=
  ⟨fun h => (move_twice a e x) ▸ h.move e,fun h => h.move e⟩

theorem exceptional {x : Tuple n k} (hx : Function.Injective x) :
    #{a : BitString n | ¬ Separated a x} ≤ k^2 := by
  let f : Fin k × Fin k → BitString n := fun ij => shift (x ij.1) (x ij.2)
  have hh : ({a | ¬ Separated a x} : Finset _) ⊆ univ.image f := by
    intro a ha
    by_contra hn
    apply (mem_filter.mp ha).2
    rintro ⟨i,u⟩ ⟨j,v⟩ he
    cases u <;> cases v <;> simp only [pair,↓reduceIte,Bool.false_eq_true] at he
    · rw [hx he]
    · exfalso
      apply hn
      exact mem_image.mpr ⟨(j,i),mem_univ _,by
        change shift (x j) (x i) = a
        rw [he,shift_comm a,shift_twice]⟩
    · exfalso
      apply hn
      exact mem_image.mpr ⟨(i,j),mem_univ _,by
        change shift (x i) (x j) = a
        rw [← he,shift_comm a,shift_twice]⟩
    rw [hx ((Rigidity.translate a).injective he)]
  exact (card_le_card hh).trans (card_image_le.trans_eq (by simp [sq]))

end Coherent.Pairs

end QGCT.Masking
