module

public import QGCT.Quantum.SatFlowSegment

/-!
# An exact charge for unselected fanout in the original circuit
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatFlow

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {L n k b m : ℕ} {C : Circuit signature L 1}
    {A B T : Finset (BitString n)} {x y : BitString n}
    {e : BitString n → BitString L}

open QGCT.Quantum.Unbranched

variable {R P : Finset (Pins C)} {v w : Pins C}

/-- All original gates read in two or more positions. The final output
position counts as one read. -/
def shared (C : Circuit signature L 1) : Finset (Fin C.size) :=
  univ.filter fun g => 2 ≤ uses C (.gate g)

@[simp] lemma mem_shared (i : Fin C.size) : i ∈ shared C ↔ 2 ≤ uses C (.gate i) := by
  simp [shared]

def roots (C : Circuit signature L 1) : Finset (Pins C) :=
  insert (C.outputs 0) ((shared C).image Wire.gate)

lemma roots_card (C : Circuit signature L 1) : (roots C).card ≤ (shared C).card + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)

def reads (C : Circuit signature L 1) (e : BitString n → BitString L) :=
  ∑ i, uses C (.input i) * inputCost e i

def debit (C : Circuit signature L 1) (e : BitString n → BitString L)
    (R : Finset (Pins C)) (w : Pins C) := if w ∈ R then 0 else cost C e R w

/-- Total duplicated formula cost of the unselected gates. -/
def excess (C : Circuit signature L 1) (e : BitString n → BitString L)
    (R : Finset (Pins C)) :=
  ∑ g, (uses C (.gate g) - 1) * debit C e R (.gate g)

lemma gate_balance (he : C.outputs 0 ∈ R) :
    (∑ i, uses C (.input i) * debit C e R (.input i)) +
      (∑ g, uses C (.gate g) * debit C e R (.gate g)) =
      ∑ g, cost C e R (.gate g) := by
  rw [sum_uses,show debit C e R (C.outputs 0) = 0 from ite_eq_left he,add_zero]
  exact sum_congr rfl fun g _ => by rw [cost];rfl

theorem charge (he : C.outputs 0 ∈ R) (hi : ∀ i, Wire.input i ∈ R → 1 ≤ uses C (.input i)) :
    ∑ w ∈ R, cost C e R w ≤ reads C e + excess C e R := by
  let paid := fun w => if w ∈ R then cost C e R w else 0
  let flux := debit C e R
  have hu : (∑ w ∈ R, cost C e R w) =
      (∑ i, paid (.input i)) + ∑ g, paid (.gate g) := by
    have h : (∑ w ∈ R, cost C e R w) = ∑ w, paid w := by
      rw [show (∑ w, paid w) = ∑ w ∈ univ.filter (· ∈ R), cost C e R w from (sum_filter _ _).symm]
      simp
    rw [h,← Equiv.sum_comp (Wire.equiv L C.size).symm,Fintype.sum_sum_type]
    rfl
  have h₁ : (∑ i, paid (.input i)) + ∑ i, uses C (.input i)*flux (.input i) ≤ reads C e := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases h : Wire.input i ∈ R
    · simp only [paid,flux,debit,ite_eq_left h,Nat.mul_zero,add_zero,cost]
      exact Nat.le_mul_of_pos_left _ (hi i h)
    simp [paid,flux,debit,h,cost]
  have h₂ : (∑ g, paid (.gate g)) + ∑ g, flux (.gate g) =
      ∑ g, cost C e R (.gate g) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun g _ => by by_cases h : Wire.gate g ∈ R <;> simp [paid,flux,debit,h]
  have h₃ : (∑ g, uses C (.gate g)*flux (.gate g)) ≤
      excess C e R + ∑ g, flux (.gate g) := by
    rw [excess,← sum_add_distrib]
    apply sum_le_sum
    intro g _
    exact (Nat.mul_le_mul_right _ (show uses C (.gate g) ≤ uses C (.gate g)-1+1 by omega)).trans_eq
      (by rw [Nat.add_mul,Nat.one_mul])
  have h₄ := gate_balance (e:=e) he
  unfold flux at h₁ h₂ h₃
  rw [hu]
  omega

lemma roots_cost (C : Circuit signature L 1) (e : BitString n → BitString L) :
    ∑ w ∈ roots C, cost C e (roots C) w ≤ reads C e := by
  have hi (i : Fin L) (h : Wire.input i ∈ roots C) : 1 ≤ uses C (.input i) := by
    simp [roots] at h
    rw [uses,ite_eq_left h]
    omega
  have hz : excess C e (roots C) = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases h : i ∈ shared C
    · have he : Wire.gate i ∈ roots C := mem_insert_of_mem (mem_image_of_mem _ h)
      rw [debit,ite_eq_left he,Nat.mul_zero]
    have ht := mt (mem_shared _).mpr h
    rw [show uses C (.gate i) - 1 = 0 by omega,Nat.zero_mul]
  simpa only [hz,add_zero] using charge (R:=roots C) (e:=e) (mem_insert_self _ _) hi

end QGCT.Quantum.SatFlow
