module

public import QGCT.Comparison.Dynamics

/-!
# Uniform decay detects membership
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform QGCT.Uniform.Level
open scoped Classical

namespace QGCT.Comparison

open scoped Topology

variable {s : Bool} {A : Set Word} {i : ℕ}

theorem power_ge (s : Bool) (i n : ℕ) (x : Word) :
    eigen s i x^n ≤ ‖effect s i ^ n‖ := by
  let v : Hilbert := lp.single 2 x 1
  have h := (lp.norm_apply_le_norm (by norm_num)
    ((effect s i^n) v) x).trans (ContinuousLinearMap.le_opNorm _ _)
  have hv : ‖v‖ = 1 := by unfold v; rw [lp.norm_single (by norm_num),norm_one]
  rw [iterate,show v x = 1 from lp.single_apply_self _ _ _,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (eigen_nonneg s i x) _),
    hv,mul_one] at h
  exact h

theorem power_le {r : ℝ} (hr : 0 ≤ r) (h : ∀ w, eigen s i w ≤ r) (n : ℕ) :
    ‖effect s i ^ n‖ ≤ r^n := by
  apply ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg hr n)
  intro v
  rw [← Real.norm_of_nonneg (pow_nonneg hr n),← norm_smul]
  apply lp.norm_mono (by norm_num)
  intro x
  rw [iterate,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (eigen_nonneg s i x) _)]
  change _ ≤ ‖r^n • v x‖
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg hr _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (eigen_nonneg _ _ _) (h x) n) (norm_nonneg _)

theorem Decides.stays (hi : Decides i A) (hn : ¬Easy s A) (n : ℕ) :
    ‖effect s i ^ n‖ = 1 := by
  refine le_antisymm (by
    simpa only [one_pow] using power_le (s := s) (i := i) zero_le_one
      (fun w => (eigen_lt s i w).le) n) ?_
  have hh (k : ℕ) : frequency k ^ n ≤ ‖effect s i ^ n‖ := by
    obtain ⟨w,rfl⟩ := hi.full hn k
    exact power_ge _ _ _ (false :: w)
  simpa only [one_pow] using le_of_tendsto (freq_limit.pow n) (Eventually.of_forall hh)

theorem Decides.decays (hi : Decides i A) (h : Easy s A) :
    ∃ k, ∀ n, ‖effect s i ^ n‖ ≤ frequency k ^ n := by
  obtain ⟨k,hk⟩ := hi.bound h
  exact ⟨k, power_le (freq_nonneg _) (fun x => ordered.monotone (hk x.tail))⟩

theorem Decides.uniform_iff (hi : Decides i A) :
    Tendsto (fun n : ℕ => ‖effect s i ^ n‖) atTop (𝓝 0) ↔ Easy s A := by
  constructor
  · intro h
    by_contra hn
    simp only [hi.stays hn] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
  intro h
  obtain ⟨k,hk⟩ := hi.decays h
  exact squeeze_zero (fun _ => norm_nonneg _) hk
    (tendsto_pow_atTop_nhds_zero_of_lt_one (freq_nonneg _) (freq_lt _))

theorem cycle_decay (C : QGCT.Uniform.Cycle) {i : ℕ} (hi : Decides i C.verifier.language) :
    (∀ v : Hilbert, Tendsto (fun n : ℕ => (effect false i ^ n) v) atTop (𝓝 0)) ∧
    (P encBits = NP encBits ↔ Tendsto (fun n : ℕ => ‖effect false i ^ n‖) atTop (𝓝 0)) ∧
    (P encBits ≠ NP encBits → ∀ n : ℕ, ‖effect false i ^ n‖ = 1) :=
  ⟨strong false i,C.easy_iff.symm.trans (hi.uniform_iff (s := false)).symm,
    fun hn => hi.stays (s := false) (mt C.easy_iff.mp hn)⟩

end QGCT.Comparison
