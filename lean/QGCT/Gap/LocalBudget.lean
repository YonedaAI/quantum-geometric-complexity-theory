module

public import QGCT.Gap.LocalRegions

/-!
# A simultaneous budget for global thresholds and local coverage

Spend three eighths on first use in a support of size at least two,
and one eighth on first use in a support of size at least three.
The local count consumes at most the remaining portion of each
binary gate, by the half and quarter bounds.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.LocalCoverage

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support

variable {n : ℕ} {f g : BooleanFunction n}

private def delta (r x y z : ℕ) :=
  if r ≤ z then (if x < r then x else 0) + (if y < r then y else 0) else 0

private theorem increment_delta (r : ℕ) (f g : BooleanFunction n) :
    increment r f g = delta r (support f).card (support g).card
      (support f ∪ support g).card := by
  simp [increment,delta,remaining,apply_ite Finset.card]

private theorem sparse {x y z : ℕ} (hz : z ≤ x+y) :
    3*delta 2 x y z + delta 3 x y z ≤ 6 := by
  unfold delta
  split_ifs <;> omega

private theorem regular {x y z : ℕ} (hz : z ≤ x+y) (h : 2 < y ∨ z < x+y) :
    3*delta 2 x y z + delta 3 x y z ≤ 4 := by
  unfold delta
  split_ifs <;> omega

private theorem dense {x y z : ℕ} (hx : 2 < x) (hy : 2 < y) :
    3*delta 2 x y z + delta 3 x y z = 0 := by
  unfold delta
  split_ifs <;> omega

theorem ordered_budget (a : Bool) (he : (support f).card ≤ (support g).card) :
    (3*increment 2 f g + increment 3 f g)*2^n + 8*jointRows a f g ≤ 8*2^n := by
  rw [increment_delta,increment_delta]
  have hz := card_union_le (support f) (support g)
  by_cases hf : 2 < (support f).card
  · rw [dense hf (hf.trans_le he),zero_mul,zero_add]
    exact Nat.mul_le_mul_left _ (rows_le _)
  have hh := joint_half a (le_of_not_gt hf) g
  by_cases h : 2 < (support g).card ∨
      (support f ∪ support g).card < (support f).card + (support g).card
  · have hu := Nat.mul_le_mul_right (2^n) (regular hz h)
    omega
  push Not at h
  have hd := card_union_eq_card_add_card.mp (le_antisymm hz h.2)
  have hp := joint_quarter a (le_of_not_gt hf) h.1 hd
  have hu := Nat.mul_le_mul_right (2^n) (sparse hz)
  omega

theorem budget (a : Bool) (f g : BooleanFunction n) :
    (3*increment 2 f g + increment 3 f g)*2^n + 8*jointRows a f g ≤ 8*2^n := by
  rcases le_total (support f).card (support g).card with he | he
  · exact ordered_budget a he
  rw [increment_comm 2,increment_comm 3,joint_comm]
  exact ordered_budget a he

end QGCT.Gap.Slices.LocalCoverage
