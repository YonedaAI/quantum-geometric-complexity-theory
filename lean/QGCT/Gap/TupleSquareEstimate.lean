module

public import QGCT.Gap.TupleSquareWindow

/-!
# A dichotomy from the chosen scale

The previous scale fails on price or on ordinary cost.
The price branch gives a linear factor in the normalized
excess bound. The ordinary branch gives only a bounded
additive exception, cubic in that bound.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Cells

open Slices
open PairTests.Isolation (Static)
open Sparse (Bound Transfer)

variable {f g : BooleanFunction n} {x : BitString n} {w a y : BitString k}


variable {V : Table (n+k) k}


namespace Excess

variable {j L t : ℕ}


def rate (b : ℕ) := 1024*(b+1)^3

theorem side_pos (d : ℕ) : 0 < side d := by unfold side; positivity

theorem side_succ (d : ℕ) : side (d+1) = side d * 2 := pow_succ _ _

theorem width_succ (d : ℕ) : width (d+1) = 4*width d := by
  rw [width,width,side_succ]
  ring

theorem volume_succ (d : ℕ) : volume (d+1) = 8*volume d := by
  rw [volume,volume,side_succ]
  ring

theorem exception (hs : side d ≤ 32*(b+1)) :
    (b+1)*width d ≤ rate b := by
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 2)).trans_eq
    (show (b+1)*(32*(b+1))^2 = rate b by unfold rate; ring)

theorem prior_cost (hh : poolCost {f} ≤ (b+1)*width (d+1))
    (hn : volume d < 2*poolCost {f}) : poolCost {f} ≤ rate b := by
  apply hh.trans
  apply exception
  have ht : volume (d+1) ≤ 16*((b+1)*width (d+1)) := by rw [volume_succ]; omega
  have hw : 0 < width (d+1) := Nat.pow_pos (side_pos _)
  apply Nat.le_of_mul_le_mul_right _ hw
  have he : side (d+1)*width (d+1) = volume (d+1) := by rw [width,volume,pow_succ' _ 2]
  rw [he,mul_assoc]
  omega

theorem alternate (h : Check n b) (f : BooleanFunction n) :
    poolCost {f} ≤ rate b ∨ poolCost {f} ≤ 4*(b+1)*units f := by
  have hd := (selected_spec f).1
  have hh := h.limits f
  rcases hd.eq_or_lt with he|ht
  · left
    apply hh.trans
    apply exception
    rw [← he]
    exact Nat.le_mul_of_pos_right 32 (Nat.succ_pos _)
  obtain ⟨d,he⟩ := Nat.exists_eq_succ_of_ne_zero (show selected f ≠ 0 by omega)
  have hn := selected_min f (show d < selected f by omega)
  rw [he] at hh
  by_cases hp : units f ≤ width d
  · left
    exact prior_cost hh (lt_of_not_ge (fun hv => hn ⟨by omega,hp,hv⟩))
  right
  rw [width_succ] at hh
  exact hh.trans ((show (b+1)*(4*width d) = 4*(b+1)*width d by ring).trans_le
    (Nat.mul_le_mul_left _ (le_of_not_ge hp)))

theorem rate_le (b : ℕ) : 8*(b+1) ≤ rate b := by
  have hh := Nat.le_self_pow (by decide : 3 ≠ 0) (b+1)
  unfold rate
  omega

end Excess

end Cells

end QGCT.Gap.Tuple