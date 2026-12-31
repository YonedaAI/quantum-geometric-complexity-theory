module

public import QGCT.Quantum.EchoEncode

/-!
# From residual sensitivity to gate count
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

variable {n m : ℕ} {C : Circuit signature n 1} {i j : Fin n}
    {g q : Fin C.size} {w : Wire n C.size} {x y z : BitString n}

open scoped Classical

variable {J : Type} [Fintype J] {f : BooleanFunction n}
    {r h : ℕ} {x' y' : J → Bool} {S : Finset J}

variable {Advice Symbol : Type} {θ : (J → Bool) → Advice} {d : ℕ}
    {T : Test f J}

lemma slot_bound (C : Circuit signature n 1) :
    Fintype.card C.Slot ≤ 2*C.size := by
  have h := Scope.slots_card C univ
  rw [show Scope.slots C univ = univ from by ext; simp,card_univ,card_univ,
    Fintype.card_fin] at h
  exact h

private lemma sum_bound {A : Type} [Fintype A] {w : A → ℕ} {b : ℕ}
    (h : ∀ i, w i ≤ b) : ∑ i, w i ≤ Fintype.card A*b := by
  simpa using sum_le_sum (s:=univ) fun i _ => h i

lemma occurrence_bound (C : Circuit signature n 1)
    (R : Wire n C.size → (J → Bool) → Symbol) (hd : 1 ≤ d)
    (hi : ∀ i, weight (R (.input i)) ≤ Fintype.card (J → Bool))
    (hg : ∀ g, weight (R (.gate g)) ≤ d*Fintype.card (J → Bool)) :
    ∑ v : Site C, influence (fun x u => R (source C u) x) v ≤
      n*Fintype.card (J → Bool) + 3*C.size*(d*Fintype.card (J → Bool)) := by
  have hs (p : C.Slot) : weight (R (C.slotWire p)) ≤ d*Fintype.card (J → Bool) := by
    cases C.slotWire p with
    | input i => exact (hi i).trans (Nat.le_mul_of_pos_left _ hd)
    | gate g => exact hg g
  have h₁ := sum_bound hi
  have h₂ := sum_bound hg
  have h₃ := (sum_bound hs).trans (Nat.mul_le_mul_right _ (slot_bound C))
  rw [Fintype.card_fin] at h₁ h₂
  rw [Fintype.sum_sum_type,← Equiv.sum_comp (Wire.equiv n C.size).symm,Fintype.sum_sum_type]
  refine (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃).trans ?_
  exact le_of_eq (by ring)

end QGCT.Quantum.Echo
