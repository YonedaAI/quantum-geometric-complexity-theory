module

public import QGCT.Continuum.Reflection
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# All continuous multipliers by Stone–Weierstrass
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion QGCT.Control

open QGCT.Ensemble

namespace QGCT.Continuum

open scoped Matrix.Norms.L2Operator
open Filter Topology CStarRing NormedSpace

theorem horizontal_continuous (z : ℂ) : Continuous (fun p => horizontal p z) := by
  let u : C(ℝ,Spin) := ⟨fun r => r • frame 0 z,continuous_id.smul continuous_const⟩
  exact ContinuousMap.continuous_postcomp u

theorem vertical_continuous : Continuous vertical := by
  let u : C(ℝ,Spin) := ⟨fun r => r • H,continuous_id.smul continuous_const⟩
  exact ContinuousMap.continuous_postcomp u

theorem closed_drive : IsClosed {p | Drive p} :=
  (closed_access stable).preimage (horizontal_continuous c)

theorem Drive.plus {p q : Profile} (hp : Drive p) (hq : Drive q) : Drive (p+q) := by
  unfold Drive at *
  rw [show horizontal (p+q) c = horizontal p c + horizontal q c by
    ext1 t
    exact add_smul (p t) (q t) (frame 0 c)]
  exact hp.add hq stable

theorem Drive.scale {p : Profile} (hp : Drive p) (r : ℝ) : Drive (r • p) := by
  unfold Drive at *
  rw [show horizontal (r • p) c = r • horizontal p c by
    ext1 t
    exact mul_smul r (p t) (frame 0 c)]
  exact hp.smul _

def multipliers : Subalgebra ℝ Profile where
  carrier := {q | ∀ p, Drive p → Drive (q*p)}
  mul_mem' := by
    intro x y hx hy p hp
    rw [mul_assoc]
    exact hx _ (hy _ hp)
  add_mem' := by
    intro x y hx hy p hp
    rw [add_mul]
    exact (hx _ hp).plus (hy _ hp)
  one_mem' := fun p hp => by rwa [one_mul]
  zero_mem' := fun p hp => by simpa using hp.scale 0
  algebraMap_mem' := fun r p hp => by rw [← Algebra.smul_def]; exact hp.scale r

theorem separates : multipliers.SeparatesPoints := by
  intro x y h
  have hm : weight ∈ multipliers := fun _ hp => (drive_split hp).1
  exact ⟨weight,⟨weight,hm,rfl⟩,fun he => h (weight_injective he)⟩

theorem multiply {p : Profile} (h : Drive p) (q : Profile) : Drive (q*p) := by
  have hc := ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints
    multipliers separates q
  have hs : IsClosed {x : Profile | Drive (x*p)} :=
    closed_drive.preimage (continuous_id.mul continuous_const)
  exact closure_minimal (s := (multipliers : Set Profile)) (fun _ hg => hg _ h) hs hc

end QGCT.Continuum
