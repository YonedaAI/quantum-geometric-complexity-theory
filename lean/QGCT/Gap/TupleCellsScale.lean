module

public import QGCT.Gap.TupleCellsEstimate

/-!
# Choosing a controlled number of equal cells

The number of cells is the least power of four large enough
both to dominate the original price at the requested scale
and to make the decoder overhead negligible at that scale.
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


variable {j : ℕ}


def units (f : BooleanFunction n) := ⌈maximumPrice {f}⌉₊

def demand (j : ℕ) (f : BooleanFunction n) := max (threshold j) (2*j*units f)

def depth (j : ℕ) (f : BooleanFunction n) := Nat.clog 4 (demand j f)

theorem sufficient (j : ℕ) (f : BooleanFunction n) :
    demand j f ≤ mass (depth j f) := Nat.le_pow_clog (by decide) _

theorem ample (j : ℕ) (f : BooleanFunction n) :
    threshold j ≤ mass (depth j f) := (le_max_left _ _).trans (sufficient _ _)

theorem depth_large (hj : 0 < j) (f : BooleanFunction n) :
    4 ≤ depth j f := large hj (ample _ _)

theorem depth_pos (hj : 0 < j) (f : BooleanFunction n) :
    0 < depth j f := Nat.lt_of_lt_of_le (by decide : 0 < 4) (depth_large hj _)

theorem near (hj : 0 < j) (f : BooleanFunction n) :
    j * maximumPrice (cells f (depth j f+depth j f)) ≤
      (j+1:ℝ) * mass (depth j f) := by
  have h₁ : 2*j*units f ≤ mass (depth j f) := (le_max_right _ _).trans (sufficient _ _)
  have h₂ := room hj (ample j f)
  have h₃ := mul_le_mul_of_nonneg_left (small f (depth_pos hj f)) (Nat.cast_nonneg j)
  have h₄ : 2*(j:ℝ)*maximumPrice {f} ≤ mass (depth j f) :=
    (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity : 0 ≤ 2*(j:ℝ))).trans
      (by exact_mod_cast h₁)
  have h₅ : 2*(j:ℝ)*slack (depth j f) ≤ mass (depth j f) := by exact_mod_cast h₂
  linarith only [h₃,h₄,h₅]

theorem demand_lt (hj : 0 < j) (f : BooleanFunction n) :
    mass (depth j f) ≤ 4*demand j f := by
  have hi : 1 < threshold j := one_lt_pow₀ (by omega : 1 < 24*j) (by decide : 4 ≠ 0)
  have hh := Nat.pow_pred_clog_lt_self 4 (hi.trans_le (le_max_left _ (2*j*units f)))
  have hd := depth_pos hj f
  change 4^(depth j f-1) < demand j f at hh
  have h := Nat.mul_le_mul_left 4 hh.le
  rwa [← pow_succ',Nat.sub_add_cancel hd] at h

theorem price_base (hf : f ∉ inputs n) : 1 ≤ maximumPrice {f} := by
  have hh := Terminal.base_price (Set.disjoint_singleton_left.mpr hf)
  simpa using hh

theorem units_le (hf : f ∉ inputs n) : (units f : ℝ) ≤ 2*maximumPrice {f} := by
  have h := price_base hf
  have hu : (units f : ℝ) < maximumPrice {f}+1 := Nat.ceil_lt_add_one (by linarith)
  linarith

theorem proportion (hj : 0 < j) (hf : f ∉ inputs n) :
    (mass (depth j f):ℝ) ≤ 4*threshold j*maximumPrice {f} := by
  have hh : 4*j ≤ threshold j := by
    unfold threshold
    have hu : 24*j ≤ (24*j)^4 := Nat.le_self_pow (by decide : 4 ≠ 0) _
    omega
  have hu : (demand j f:ℝ) ≤ threshold j * maximumPrice {f} := by
    rw [demand,Nat.cast_max,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    have h := price_base hf
    apply max_le (le_mul_of_one_le_right (by positivity) h)
    have he : 4*(j:ℝ) ≤ threshold j := by exact_mod_cast hh
    linarith only [mul_le_mul_of_nonneg_left (units_le hf) (Nat.cast_nonneg j),
      mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ maximumPrice {f})]
  have hd : (mass (depth j f):ℝ) ≤ 4*demand j f := by exact_mod_cast demand_lt hj f
  linarith

end Cells

end QGCT.Gap.Tuple