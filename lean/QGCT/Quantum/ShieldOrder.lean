module

public import QGCT.Quantum.SwitchGraph

/-!
# A pair of cyclic orders tolerating arbitrary crossed entries

The nine positions have a first traversal with successor function `route`.
In the other traversal each position borrows the successor of the next
label. Rows 0 and 5 can also use columns 0, 1, 3 and 5. Rows 1 and 3
can also use columns 1 and 5. A spanning tour avoiding the 0-to-1
choice uses the original successor at every marked position.
-/

@[expose] public section

noncomputable section

open Finset Equiv Equiv.Perm QGCT.BooleanSemantics

namespace QGCT.Quantum.Shield

abbrev Label := Fin 9

def route : Label → Label := ![2,3,5,0,7,6,8,1,4]

def turn (i : Label) : Label := i + 1

def Full (v : Label → Label) : Prop :=
  ∀ W : Finset Label, W.Nonempty → (∀ i ∈ W, route (v i) ∈ W) → W = univ

def Admissible (i j : Label) : Prop :=
  j = i ∨ j = turn i ∨ ((i = 0 ∨ i = 5) ∧ (j = 0 ∨ j = 1 ∨ j = 3 ∨ j = 5)) ∨
    ((i = 1 ∨ i = 3) ∧ (j = 1 ∨ j = 5))

variable {v : Label → Label}

private theorem trap {W : Finset Label} (hc : Full v)
    (hn : W.Nonempty) (hs : W ≠ univ) (he : ∀ i ∈ W, route (v i) ∈ W) : False :=
  hs (hc W hn he)

private theorem excluded (hc : Full v) :
    v 0 ≠ 3 ∧ v 3 ≠ 1 ∧
    (v 0 = 0 → v 2 ≠ 3) ∧ (v 2 = 2 → v 5 ≠ 0) ∧ (v 4 = 4 → v 7 ≠ 8) ∧
    (v 0 = 0 → v 2 = 2 → v 5 ≠ 3) ∧
    (v 0 = 0 → v 2 = 2 → v 5 = 1 → v 3 ≠ 3) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro h
    apply trap (W:={0}) hc (by decide) (by decide)
    intro i hi
    rw [mem_singleton.mp hi,h]
    decide
  · intro h
    apply trap (W:={3}) hc (by decide) (by decide)
    intro i hi
    rw [mem_singleton.mp hi,h]
    decide
  · intro h e
    apply trap (W:={0,2}) hc (by decide) (by decide)
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl <;> first | rw [h]; decide | rw [e]; decide
  · intro h e
    apply trap (W:={2,5}) hc (by decide) (by decide)
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl <;> first | rw [h]; decide | rw [e]; decide
  · intro h e
    apply trap (W:={4,7}) hc (by decide) (by decide)
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl <;> first | rw [h]; decide | rw [e]; decide
  · intro a b c
    apply trap (W:={0,2,5}) hc (by decide) (by decide)
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> simp only [a,b,c] <;> decide
  intro a b c d
  apply trap (W:={0,2,5,3}) hc (by decide) (by decide)
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> simp only [a,b,c,d] <;> decide

private theorem rows (ha : ∀ i, Admissible i (v i)) (h : v 0 ≠ 1) :
    (v 0 = 0 ∨ v 0 = 3 ∨ v 0 = 5) ∧
    (v 1 = 1 ∨ v 1 = 2 ∨ v 1 = 5) ∧
    (v 2 = 2 ∨ v 2 = 3) ∧
    (v 3 = 3 ∨ v 3 = 4 ∨ v 3 = 1 ∨ v 3 = 5) ∧
    (v 4 = 4 ∨ v 4 = 5) ∧
    (v 5 = 5 ∨ v 5 = 6 ∨ v 5 = 0 ∨ v 5 = 1 ∨ v 5 = 3) ∧
    (v 6 = 6 ∨ v 6 = 7) ∧ (v 7 = 7 ∨ v 7 = 8) ∧ (v 8 = 8 ∨ v 8 = 0) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (show ∀ j, Admissible 0 j → j ≠ 1 → j = 0 ∨ j = 3 ∨ j = 5 by
      unfold Admissible; decide) _ (ha 0) h
  · exact (show ∀ j, Admissible 1 j → j = 1 ∨ j = 2 ∨ j = 5 by
      unfold Admissible; decide) _ (ha 1)
  · exact (show ∀ j, Admissible 2 j → j = 2 ∨ j = 3 by unfold Admissible; decide) _ (ha 2)
  · exact (show ∀ j, Admissible 3 j → j = 3 ∨ j = 4 ∨ j = 1 ∨ j = 5 by
      unfold Admissible; decide) _ (ha 3)
  · exact (show ∀ j, Admissible 4 j → j = 4 ∨ j = 5 by unfold Admissible; decide) _ (ha 4)
  · exact (show ∀ j, Admissible 5 j → j = 5 ∨ j = 6 ∨ j = 0 ∨ j = 1 ∨ j = 3 by
      unfold Admissible; decide) _ (ha 5)
  · exact (show ∀ j, Admissible 6 j → j = 6 ∨ j = 7 by unfold Admissible; decide) _ (ha 6)
  · exact (show ∀ j, Admissible 7 j → j = 7 ∨ j = 8 by unfold Admissible; decide) _ (ha 7)
  exact (show ∀ j, Admissible 8 j → j = 8 ∨ j = 0 by unfold Admissible; decide) _ (ha 8)

theorem force (ha : ∀ i, Admissible i (v i)) (hinj : Function.Injective v)
    (hc : Full v) (h : v 0 ≠ 1) : v 0 = 0 ∧ v 1 = 1 ∧ v 3 = 3 ∧ v 5 = 5 := by
  obtain ⟨a,b,c,d,e,f,g,h',i⟩ := rows ha h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := excluded hc
  have hu (j l : Label) : v j = v l → j = l := fun t => hinj t
  grind

end QGCT.Quantum.Shield
