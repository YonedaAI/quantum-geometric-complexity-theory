module

public import QGCT.Ensemble.Transfer
public import QGCT.Ensemble.Classification

/-!
# The exact uniform criterion for a countable bank of verifier readings
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter
open scoped Classical
open QGCT.Spectral QGCT.Comparison

open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform

open QGCT.Torsion

open QGCT.Control

namespace QGCT.Ensemble

open Topology
open scoped Matrix.Norms.L2Operator

variable (s : Bool) (i : ℕ)

theorem fade : Tendsto (reading s i) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M,hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2:ℝ) < 1)
  refine ⟨Blocks.highest (stream s i) M,?_⟩
  intro d hd
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (read_interval s i d).1]
  have hz := Blocks.approximation_zero (stream s i) M hd
  unfold Blocks.approx at hz
  have h := (Torsion.error s i M d).2
  rw [hz] at h
  linarith

theorem sparse : Sparse (reading s i) := by
  intro r hr
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (fade s i) r hr
  refine ⟨range N,?_⟩
  intro j hj
  refine ⟨j,mem_range.mpr ?_,rfl⟩
  by_contra! h
  exact hj.not_gt (by simpa [Real.dist_eq] using hN j h)

def NullIndependent (t : ℕ → ℝ) :=
  ∀ f : ℕ → Spin, (∀ j, Special (f j)) → Tendsto f atTop (𝓝 1) → Uniform t f

theorem null_iff : NullIndependent (reading s i) ↔ Independent (reading s i) := by
  have ht := small_reading s i
  have hp := fun j => (read_interval s i j).1
  rw [independent ht hp]
  constructor
  · intro h
    have hh (k : ℕ) : (fun j : ℕ => if j = k then Control.probe else (1:Spin)) ∈ bank (reading s i) := by
      apply Uniform.mem
      apply h
      · intro j
        split
        · exact probe_special
        exact identity
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop k] with j hj
      simp [hj.ne']
    constructor
    · intro k
      have hx : Control.probe ∈ reach tick (reflect (reading s i k)) := by simpa using single (hh k) k
      exact lt_of_le_of_ne (hp k) (fun he => zero_misses (he.symm ▸ hx))
    intro j k he
    by_contra hn
    exact probe_ne (by simpa [Ne.symm hn] using together (hh j) he)
  rintro ⟨h,h'⟩ f hf hl
  refine uniform_identity ht hp (sparse s i) hf (fun j k he => congrArg f (h' he)) ?_
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hl ε hε
  refine ⟨_,h N,?_⟩
  intro j hj
  have he : N ≤ j := le_of_not_gt (fun hj' =>
    hj.not_ge (((Blocks.fall s i) hj'.le).trans (le_abs_self _)))
  rw [← dist_eq_norm]; exact hN j he

theorem fixed_probe : ¬ Uniform (reading s i) (fun _ => Control.probe) := by
  intro h
  obtain ⟨A,hA,_,hz⟩ := h.anchor (small_reading _ _)
  have he : Control.probe = A := by
    by_contra hn
    have hh := dist_pos.mpr hn
    obtain ⟨r,hr,hm⟩ := hz _ hh
    obtain ⟨k,hk⟩ := (Metric.tendsto_nhds.mp (fade s i) r hr).exists
    have ht := hm k (by simpa [Real.dist_eq] using hk)
    rw [dist_eq_norm] at ht
    exact (lt_irrefl _) ht
  exact zero_misses (he.symm ▸ hA)

theorem binary_uniform :
    ∃ (C : Cycle) (i : ℕ), Decides i C.verifier.language ∧
      (P encBits ≠ NP encBits ↔ NullIndependent (reading false i)) ∧
      (NullIndependent (reading false i) ↔ Independent (reading false i)) ∧
      ¬ Uniform (reading false i) (fun _ => Control.probe) := by
  obtain ⟨C,i,hi,hc,_⟩ := binary_joint
  exact ⟨C,i,hi,hc.trans (null_iff false i).symm,null_iff false i,fixed_probe false i⟩

end QGCT.Ensemble
