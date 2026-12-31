module

public import QGCT.Pulse.Resonance
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Time averages for a common phase advance
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Finset Filter Topology

namespace QGCT.Pulse

open MeasureTheory UnitAddTorus

variable {ι : Type*} [Fintype ι]

abbrev haar (ι : Type*) [Fintype ι] : Measure (UnitAddTorus ι) :=
  Measure.pi fun _ => AddCircle.haarAddCircle (T := 1)

abbrev Test (ι : Type*) [Fintype ι] := C(UnitAddTorus ι,ℂ)

def space (f : Test ι) : ℂ := ∫ x, f x ∂haar ι

def avg (u : UnitAddTorus ι) (n : ℕ) (f : Test ι) : Test ι where
  toFun x := (∑ j ∈ range (n+1), f (x + j • u)) / ↑(n+1)
  continuous_toFun := by fun_prop

def diff (u : UnitAddTorus ι) (n : ℕ) (f : Test ι) : Test ι :=
  avg u n f - ContinuousMap.const _ (space f)

def Settles (u : UnitAddTorus ι) (f : Test ι) :=
  Tendsto (fun n => diff u n f) atTop (𝓝 0)

variable (u : UnitAddTorus ι) (n : ℕ) (f g : Test ι)

theorem avg_apply (x : UnitAddTorus ι) :
    avg u n f x = (∑ j ∈ range (n+1), f (x + j • u)) / ↑(n+1) := rfl

theorem diff_apply (x : UnitAddTorus ι) : diff u n f x = avg u n f x - space f := rfl

theorem add (f g : Test ι) : diff u n (f+g) = diff u n f + diff u n g := by
  have he : space (f+g) = space f + space g :=
    integral_add (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g))
  ext x
  simp only [add_apply,diff_apply,avg_apply,he,sum_add_distrib,add_div]
  ring

theorem linear (c : ℂ) : diff u n (c • f) = c • diff u n f := by
  have he : space (c • f) = c * space f := integral_const_mul c f
  ext x
  simp only [smul_apply,diff_apply,avg_apply,he,smul_eq_mul,← mul_sum]
  ring

theorem avg_norm : ‖avg u n f‖ ≤ ‖f‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => ?_
  rw [avg_apply,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (fun j _ => f.norm_coe_le_norm (x + j • u))).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

theorem space_norm : ‖space f‖ ≤ ‖f‖ := by
  simpa only [space,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
    (μ := haar ι) (Eventually.of_forall fun x => f.norm_coe_le_norm x)

theorem diff_norm : ‖diff u n f‖ ≤ 2 * ‖f‖ := by
  rw [diff,two_mul]
  apply (norm_sub_le _ _).trans
  refine add_le_add (avg_norm _ _ _) ?_
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => space_norm f

end QGCT.Pulse
