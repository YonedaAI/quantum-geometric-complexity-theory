module

public import QGCT.Pulse.Modes

/-!
# Uniform convergence to Haar measure for every continuous test
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Finset Filter Topology

namespace QGCT.Pulse

open MeasureTheory UnitAddTorus

variable {ι : Type*} [Fintype ι]

variable {u : UnitAddTorus ι} {f g : Test ι}

theorem Settles.add (hf : Settles u f) (hg : Settles u g) : Settles u (f+g) := by
  simpa only [Settles,Pulse.add,add_zero] using
    (show Tendsto (fun n => diff u n f + diff u n g) atTop (𝓝 (0+0)) from
      Tendsto.add hf hg)

theorem Settles.smul (hf : Settles u f) (c : ℂ) : Settles u (c • f) := by
  have hz : c • (0 : Test ι) = 0 := by ext1 x; simp
  simpa only [Settles,linear,hz] using
    (show Tendsto (fun n => c • diff u n f) atTop (𝓝 (c • 0)) from Tendsto.const_smul hf c)

theorem span_settles (hu : Aperiodic u)
    (hf : f ∈ Submodule.span ℂ (Set.range (mFourier (d := ι)))) : Settles u f := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨m,rfl⟩ := h
    exact mode_all hu _
  | zero =>
    have h := (mode_all hu 0).smul (0:ℂ)
    rwa [show (0:ℂ) • mFourier (0 : ι → ℤ) = 0 by ext1 x; simp] at h
  | add _ _ _ _ hh hg => exact hh.add hg
  | smul c _ _ h => exact h.smul c

theorem uniform (hu : Aperiodic u) (f : Test ι) : Settles u f := by
  have hx : f ∈ closure (↑(Submodule.span ℂ (Set.range (mFourier (d := ι)))) : Set (Test ι)) := by
    change f ∈ (Submodule.span ℂ (Set.range (mFourier (d := ι)))).topologicalClosure
    rw [span_mFourier_closure_eq_top]
    trivial
  rw [Settles,Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g,hg,he⟩ := Metric.mem_closure_iff.mp hx (ε/4) (by positivity)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (span_settles hu hg) (ε/2) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  have h := hN n hn
  rw [dist_zero_right] at h ⊢
  rw [dist_eq_norm] at he
  have hd := add u n (f-g) g
  rw [sub_add_cancel] at hd
  rw [hd]
  exact (norm_add_le _ _).trans_lt (by linarith [diff_norm u n (f-g)])

end QGCT.Pulse
