module

public import QGCT.Locality.Ceiling

/-!
# Deterministic projection signatures using logarithmically many shared inputs
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Locality

variable {n m k : ℕ}

namespace Signs

def origin (n : ℕ) : BitString n := fun _ => false

def edge (i : Fin n) : BitString n := fun j => decide (i = j)

variable (a : Fin n → BitString m)

def test (t : Fin m) : BitString n := fun j => a j t

def signatureOf (f : BooleanFunction n) : BitString m := f ∘ test a

def points (i : Fin n) := insert (origin n) (insert (edge i) (univ.image (test a)))

theorem width (i : Fin n) : (points a i).card ≤ m + 2 := by
  unfold points
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans ?_) _)) _)
  rw [card_univ,Fintype.card_fin]

def Mark (i : Fin n) (f : BooleanFunction n) :=
  f (origin n) ≠ f (edge i) ∧ (f (origin n) ≠ false ∨ signatureOf a f ≠ a i)

theorem local_mark (i : Fin n) {f g : BooleanFunction n}
    (h : ∀ x ∈ points a i, f x = g x) : Mark a i f ↔ Mark a i g := by
  have he : signatureOf a f = signatureOf a g := by
    funext t
    exact h _ (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_univ t))))
  rw [Mark,Mark,he,h _ (mem_insert_self _ _),h _ (mem_insert_of_mem (mem_insert_self _ _))]

def Paid (i : Fin n) (S : Pool n) := ∃ f ∈ S, Mark a i f

theorem paid_insert (i : Fin n) (S : Pool n) (f : BooleanFunction n) :
    Paid a i (insert f S) ↔ Mark a i f ∨ Paid a i S := by simp [Paid]

theorem inputs_unpaid (i : Fin n) : ¬ Paid a i (inputs n) := by
  rintro ⟨f,⟨j,rfl⟩,hh⟩
  by_cases h : i = j
  · subst j
    exact hh.2.elim (fun he => he rfl) (fun he => he rfl)
  exact hh.1 (by simp [origin,edge,h])

def row (i : Fin n) : Row n where
  points := points a i
  value S := if Paid a i S then 1/2 else 0
  mono := by
    intro T U h
    dsimp only
    by_cases ht : Paid a i T
    · obtain ⟨f,hf,he⟩ := ht
      rw [ite_eq_left (show Paid a i T from ⟨f,hf,he⟩),ite_eq_left
        (show Paid a i U from ⟨f,h hf,he⟩)]
    rw [ite_eq_right ht]
    split <;> norm_num
  agree S f g h := by
    simp only [paid_insert,local_mark a i h]

theorem charge (i : Fin n) (S : Pool n) (f : BooleanFunction n) :
    (row a i).charge S f = if Mark a i f ∧ ¬ Paid a i S then 1/2 else 0 := by
  simp only [Row.charge,row,paid_insert]
  by_cases hm : Mark a i f <;> by_cases hp : Paid a i S <;> simp [hp,hm]

end Signs

end QGCT.Locality
