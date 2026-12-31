module

public import QGCT.Catalog.SATFull

/-!
# Distance times information on arbitrary selected negative runs

With 2^h selected names, sound rejection requires strictly more
than h−1 snapshot bits per unit of the distance between the two
copies of the address, on average over the selected names.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Paired

def distance (d p : ℕ) := 8*d+(19+11*p)

theorem slots (d p : ℕ) : Fintype.card (Slot d p) = distance d p := by
  simp [Slot,Offset,Middle,distance]

theorem strict_cost {α β : Type*} [Fintype α] [Fintype β] {w : α → List β}
    (hb : Fintype.card β < 2^b) (hp : 0 < b) (hw : Function.Injective w)
    (hs : 2^h ≤ Fintype.card α) (hh : 0 < h) :
    Fintype.card α * (h-1) < b * ∑ i, (w i).length := by
  have hu := deficit (r := 0) (u := fun _ : α => fun _ => true) (S := univ)
    (w := w) hb hp (fun i _ j _ he => hw (Prod.mk.inj he).2) h
  simp only [pow_zero,one_mul] at hu
  have he : Fintype.card α * h ≤ (∑ i, (h - b*(w i).length)) + b * ∑ i, (w i).length := by
    rw [mul_sum,← sum_add_distrib,← card_univ,← smul_eq_mul,← sum_const]
    exact sum_le_sum (fun _ _ => by omega)
  have hc : Fintype.card α ≤ Fintype.card α * h := Nat.le_mul_of_pos_right _ hh
  rw [Nat.mul_sub_left_distrib,Nat.mul_one]
  omega

variable [Finite Q] (H : Clear M p T S R)
include H

theorem Clear.average (hh : 2^h ≤ R.card) (hp : 0 < h) :
    R.card * (distance d p * (h-1)) <
      costBits k Q T S * ∑ i : ↥R, moveStepCount M (sample p i.val i.val) T := by
  let _ := Fintype.ofFinite Q
  have hu := card_canonicalSnapshot_lt_two_pow k (min S (k*(T+1))) Q
  have hb : 0 < costBits k Q T S := by
    obtain ⟨i,hi⟩ := card_pos.mp ((Nat.two_pow_pos h).trans_le hh)
    have hx := two_le_card_canonicalSnapshot (State := Q)
      (runsInSpace_effective M (H.runs _ hi)).2
    by_contra! hn
    change Fintype.card _ < 2^(costBits k Q T S) at hu
    rw [Nat.eq_zero_of_le_zero hn,pow_zero] at hu
    omega
  calc
    _ = ∑ _ : Slot d p, (Fintype.card ↥R * (h-1)) := by
      rw [sum_const,card_univ,slots,Fintype.card_coe,smul_eq_mul]; ring
    _ < ∑ a : Slot d p, costBits k Q T S * ∑ i : ↥R, (H.whole a i).length := by
      apply sum_lt_sum_of_nonempty
      · exact ⟨Sum.inr ⟨0,by omega⟩,mem_univ _⟩
      intro a _
      exact strict_cost hu hb (H.whole_inj a) (by simpa using hh) hp
    _ ≤ _ := by
      rw [← mul_sum,sum_comm]
      exact Nat.mul_le_mul_left _ (sum_le_sum (fun i _ => H.all_moves i))

theorem Clear.product (hh : 2^h ≤ R.card) (hp : 0 < h) :
    distance d p * (h-1) < costBits k Q T S * T := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le R.card)
  refine (H.average hh hp).trans_le ?_
  calc
    _ ≤ costBits k Q T S * ∑ _ : ↥R, T :=
      Nat.mul_le_mul_left _ (sum_le_sum (fun _ _ => moveStepCount_le _ _ _))
    _ = _ := by rw [sum_const,card_univ,Fintype.card_coe,smul_eq_mul]; ring

end Paired

end QGCT.Catalog.Split
