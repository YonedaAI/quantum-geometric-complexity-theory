module

public import QGCT.Cycles.SatOrientationDensity

/-!
# A fixed polynomial comparison with vanishing agreement on raw data
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

namespace Orientation

open Cslib.Logic.PL
variable {A B D : Description} {R : List Bool → Bool}

open Filter Topology

def fraction (D : Description) (n : ℕ) := ((equalAnswers D n).card : ℝ) / 2^n

theorem divided (c : ℕ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => n/c) atTop atTop := by
  refine tendsto_atTop.mpr fun t => ?_
  filter_upwards [eventually_ge_atTop (t*c)] with n hn
  exact (Nat.le_div_iff_mul_le hc).mpr hn

theorem fraction_bound {b : ℕ} (hn : max 100 b < n) :
    fraction (outside b) n ≤ (65535/65536 : ℝ)^(n/16) := by
  have hb : ((equalAnswers (outside b) n).card : ℝ) ≤
      (65535 : ℝ)^(n/16) * (2:ℝ)^(n%16) := by
    have ht := equal_bound hn
    rw [show (2:ℕ)^16 - 1 = 65535 by decide] at ht
    exact_mod_cast ht
  have he : (2:ℝ)^n = 65536^(n/16) * (2:ℝ)^(n%16) := by
    rw [show (65536:ℝ) = 2^16 by norm_num,← pow_mul,← pow_add,
      show 16*(n/16)+n%16=n by omega]
  rw [fraction,he,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right hb (show 0 ≤ (65536:ℝ)^(n/16) by positivity)).trans_eq
    (by ring)

theorem fraction_zero (b : ℕ) :
    Tendsto (fraction (outside b)) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (65535/65536 : ℝ))
    (by norm_num) (by norm_num)).comp (divided 16 (by decide))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun n => by simp only [fraction]; positivity
  filter_upwards [eventually_gt_atTop (max 100 b)] with n hn
  exact fraction_bound hn

theorem far_fixed (b : ℕ) :
    ∃ D : Description, Bounded D ∧ Keeps (fun _ => false) b D ∧
      Tendsto (fraction D) atTop (𝓝 0) :=
  ⟨outside b,(example_fixed b).1,(example_fixed b).2,fraction_zero b⟩

end Orientation

end PrefixGeometry

end QGCT.Cycles
