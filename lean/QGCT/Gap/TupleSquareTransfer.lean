module

public import QGCT.Gap.TupleSquareEstimate

/-!
# Two-way bounds between scalar distortion and residual work

After subtracting the mandatory count and dividing by its
square root, bounded residual ordinary cost on these narrow
partitions is equivalent to bounded scalar distortion. Both
transfers are uniform in the data arity.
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


def Scalar (n b : ℕ) := ∀ f : BooleanFunction n, HasFactor {f} b

theorem backward (h : Check n b) : Scalar n (rate b) := by
  intro f
  by_cases hx : f ∈ inputs n
  · exact Cells.trivial f (by have := rate_le b; omega) (Or.inr hx)
  apply hasFactor_iff_maximum.mpr
  rcases alternate h f with hl|hl
  · have hh : (poolCost {f}:ℝ) ≤ rate b := by exact_mod_cast hl
    exact hh.trans (le_mul_of_one_le_right (by positivity) (price_base hx))
  have hh : (poolCost {f}:ℝ) ≤ (4:ℝ)*(b+1)*units f := by exact_mod_cast hl
  have hm : (8:ℝ)*(b+1) ≤ rate b := by exact_mod_cast rate_le b
  apply hh.trans
  apply (mul_le_mul_of_nonneg_left (units_le hx) (by positivity : 0 ≤ (4:ℝ)*(b+1))).trans
  rw [show (4:ℝ)*(b+1)*(2*maximumPrice {f}) = 8*(b+1)*maximumPrice {f} by ring]
  exact mul_le_mul_of_nonneg_right hm (zero_le_one.trans (price_base hx))

theorem estimate (hd : 5 ≤ d)
    (hp : maximumPrice (cells f (4*d)) ≤ area d + 4*(width d:ℝ)) :
    maximumPrice {f} ≤ 6*(width d:ℝ) := by
  have hh : (1024:ℝ) ≤ width d := by exact_mod_cast width_large hd
  linarith [price_min f hd]

theorem forward (h : Scalar n b) : Check n (6*b+3) := by
  intro d hd _ V hV
  let f := read V
  have he : V = cell f := recover hV.regular hV.binary
  have hp : maximumPrice (cells f (4*d)) ≤ area d + 4*(width d:ℝ) := by
    have hh := hV.high
    rw [he] at hh
    exact hh
  have hh := (hasFactor_iff_maximum.mp (h f)).trans
    (mul_le_mul_of_nonneg_left (estimate hd hp) (Nat.cast_nonneg b))
  have hc : poolCost {f} ≤ b*(6*width d) := by exact_mod_cast hh
  rw [he]
  exact (shared f hd).cost.trans ((Nat.add_le_add_right (by simpa only [one_mul] using hc :
    1*poolCost {f} ≤ b*(6*width d)) _).trans_eq (by ring))

end Excess

end Cells

end QGCT.Gap.Tuple