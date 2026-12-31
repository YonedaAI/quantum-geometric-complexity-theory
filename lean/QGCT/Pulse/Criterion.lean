module

public import QGCT.Pulse.Rotation
public import QGCT.Control.Closure

/-!
# The obstruction to repeated rotation at a silent level
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Finset Filter Topology

namespace QGCT.Pulse

open MeasureTheory UnitAddTorus

variable {ι : Type*}

open QGCT.Control QGCT.Torsion Real
open scoped Matrix.Norms.L2Operator

def Recurs (t : ι → ℝ) :=
  ∀ a : ι → ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k : ℕ, ∃ n ∈ Icc k (k+N),
    ∀ i, ‖run (t i) (pulse n) - tilt (a i)‖ < ε

theorem probe_tilt : tilt (arccos (3/5)) = probe := by
  have he : √(1-(3/5:ℝ)^2) = 4/5 := by
    rw [show 1-(3/5:ℝ)^2 = (4/5:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [tilt,cos_arccos (by norm_num) (by norm_num),sin_arccos,he]
  rfl

theorem charged {t : ι → ℝ} (hr : Recurs t) (i : ι) : t i ≠ 0 := by
  intro h
  apply zero_misses
  change probe ∈ closure (Submonoid.closure {tick, reflect 0} : Set Spin)
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨_,hN⟩ := hr (fun _ => arccos (3/5)) ε he
  obtain ⟨n,_,hn⟩ := hN 0
  have hv := hn i
  rw [h,probe_tilt,← dist_eq_norm,dist_comm] at hv
  refine ⟨_,?_,hv⟩
  have ha : tick ∈ Submonoid.closure ({tick, reflect 0} : Set Spin) :=
    Submonoid.subset_closure (by simp)
  have hb : reflect 0 ∈ Submonoid.closure ({tick, reflect 0} : Set Spin) :=
    Submonoid.subset_closure (by simp)
  rw [pulse_run (le_refl 0) (by norm_num),← tilt_pow,← pulse_turn (le_refl 0) (by norm_num)]
  exact Submonoid.pow_mem _ (Submonoid.mul_mem _ (Submonoid.pow_mem _ ha 3) hb) n

end QGCT.Pulse
