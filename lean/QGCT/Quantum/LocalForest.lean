module

public import QGCT.Quantum.LocalTerminal

/-!
# Leaf accounting across many pieces

A label denotes a surviving variable whose occurrences are confined
to one piece. It need not have only one syntactic occurrence there.
Counting distinct pieces is what permits repeated operands without
a separate rule for idempotence.
-/

@[expose] public section

open Finset Cslib Cslib.Circuits

namespace QGCT.Quantum.Scope

variable {n g : ℕ} (R : Finset (Fin g)) (F : Fin g → Piece n g)

def bill (w : Wire n g → ℕ) := ∑ t ∈ R, (F t).tally w

def owners (i : Fin n) := R.filter fun t => 0 < (F t).hits i

def labels (A : Finset (Fin n)) := A.filter fun i => (owners R F i).card = 1

def residue (S H : Finset (Fin n)) (z : BitString n) :=
  fun t => (F t).replace (assign (S ∪ H)ᶜ z)

def force (i : Fin n) (b : Bool) := fun t => (F t).replace (pin i b)

theorem residue_erase {S H : Finset (Fin n)} (hd : Disjoint H S)
    {i : Fin n} (hi : i ∈ H) (z : BitString n) (b : Bool) :
    residue F S (H.erase i) (Function.update z i b) = force (residue F S H z) i b := by
  have he : (S ∪ H.erase i)ᶜ = insert i (S ∪ H)ᶜ := by
    ext j
    by_cases h : j = i
    · simp [h,disjoint_left.mp hd hi]
    simp [h]
  funext t
  rw [residue,he]
  exact (F t).replace_insert (S:=(S ∪ H)ᶜ) (i:=i) (by simp [hi]) z b

theorem bill_residue (S H : Finset (Fin n)) (z : BitString n) (w : Wire n g → ℕ) :
    bill R (residue F S H z) w ≤ bill R F w :=
  sum_le_sum fun _ _ => Term.tally_replace _ _ _

theorem bill_input_mono {A B : Finset (Fin n)} (h : A ⊆ B) :
    bill R F (weight A) ≤ bill R F (weight B) := by
  apply sum_le_sum
  intro t _
  rw [Term.tally_weight,Term.tally_weight]
  exact sum_le_sum_of_subset h

theorem owner_count (A : Finset (Fin n)) :
    (∑ i ∈ A, (owners R F i).card) ≤ bill R F (weight A) := by
  unfold bill owners
  simp_rw [Term.tally_weight,card_filter]
  rw [sum_comm]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> omega

theorem charge (A B : Finset (Fin n))
    (hA : ∀ i ∈ A, (owners R F i).Nonempty)
    (hB : ∀ i ∈ B, 2 ≤ (owners R F i).card) (hs : B ⊆ A) :
    A.card+B.card ≤ bill R F (weight A) := by
  apply le_trans _ (owner_count R F A)
  have he : A.filter (fun i => i ∈ B) = B := by ext; simp; exact fun h => hs h
  calc
    _ = ∑ i ∈ A, (1 + if i ∈ B then 1 else 0) := by
      rw [sum_add_distrib,← card_filter,he,card_eq_sum_ones A]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      by_cases h : i ∈ B
      · simpa [h] using hB i h
      simpa [h] using card_pos.mpr (hA i hi)

theorem masks_fixed {S : Finset (Fin n)} (hs : bill R F (weight S) ≤ S.card)
    (hS : ∀ i ∈ S, (owners R F i).Nonempty) {i : Fin n} (hi : i ∈ S) :
    (owners R F i).card = 1 := by
  have h := card_pos.mpr (hS i hi)
  by_contra hh
  have h' := charge R F S {i} hS (by simpa using (show 2 ≤ (owners R F i).card by omega))
    (singleton_subset_iff.mpr hi)
  rw [card_singleton] at h'
  omega

theorem mask_floor {S : Finset (Fin n)} (hS : ∀ i ∈ S, (owners R F i).Nonempty) :
    S.card ≤ bill R F (weight S) := by
  simpa using charge R F S ∅ hS (by simp) (empty_subset _)

theorem owners_after_force (i : Fin n) (b : Bool) (w : Wire n g → ℕ) :
    bill R (force F i b) w ≤ bill R F w :=
  sum_le_sum fun _ _ => Term.tally_replace _ _ _

theorem zero_forced (i : Fin n) (b : Bool) (t : Fin g) : (force F i b t).hits i = 0 := by
  apply Term.replace_zero
  intro w hw
  cases w with
  | gate => rfl
  | input j => by_cases he : j = i <;> simp [weight,pin,he] at hw ⊢

end QGCT.Quantum.Scope
