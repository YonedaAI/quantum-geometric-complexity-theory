module

public import QGCT.Spectral.Hierarchy
public import QGCT.Shift.Transfer

/-!
# A single state on the common address Hilbert space

All low-level spectral tests use expectations in one unit vector.
The state does not depend on the language, clock or decision procedure.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform QGCT.Uniform.Level
open scoped Classical

open QGCT.Spectral
open scoped Topology

namespace QGCT.Comparison

open scoped InnerProductSpace ENNReal

def amp (x : Word) : ℂ :=
  if x ∈ Set.range (fun j => ports (j,false)) then ↑(Real.sqrt (mass (index x.tail))) else 0

@[simp] theorem amp_port (j : ℕ) :
    amp (ports (j,false)) = ↑(Real.sqrt (mass j)) := by
  rw [amp,ite_eq_left (show ports (j,false) ∈ Set.range (fun j => ports (j,false))
    from ⟨j,rfl⟩),port,List.tail_cons,index_word]

theorem amp_mem : Memℓp amp 2 := by
  apply memℓp_gen
  rw [← (port_injective ports false).summable_iff (fun x hx => by rw [amp,ite_eq_right hx]; simp)]
  simp only [Function.comp_def,amp_port,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),ENNReal.toReal_ofNat,Real.rpow_ofNat,
    Real.sq_sqrt (mass_pos _).le]
  exact normalized.summable

def state : Hilbert := ⟨amp,amp_mem⟩

theorem measured (s : Bool) (i n : ℕ) :
    ⟪state,(effect s i ^ n) state⟫_ℂ = ↑(moment mass (sample s i) n) := by
  rw [lp.inner_eq_tsum,← (port_injective ports false).tsum_eq]
  · rw [moment,Complex.ofReal_tsum]
    refine tsum_congr fun j => ?_
    rw [iterate,RCLike.inner_apply]
    change (↑(sample s i j ^ n) : ℂ) * amp (ports (j,false)) *
      starRingEnd ℂ (amp (ports (j,false))) = _
    rw [amp_port,Complex.conj_ofReal,mul_assoc,← sq,← Complex.ofReal_pow,
      Real.sq_sqrt (mass_pos _).le,← Complex.ofReal_mul,mul_comm]
  intro x hx
  by_contra h
  apply hx
  change ⟪amp x,_⟫_ℂ = 0
  rw [amp,ite_eq_right h,inner_zero_left]

theorem unit_state : ‖state‖ = 1 := by
  have h := measured false 0 0
  simp only [pow_zero,moment,mul_one,normalized.tsum_eq,
    Complex.ofReal_one] at h
  change ⟪state,state⟫_ℂ = 1 at h
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),h]
  simp

def correlation (s : Bool) (i n : ℕ) : ℝ :=
  (⟪state,(effect s i ^ n) state⟫_ℂ).re

def observed (s : Bool) (i d : ℕ) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  Matrix.of fun r c => correlation s i (r.val+c.val)

theorem observed_eq (s : Bool) (i d : ℕ) :
    observed s i d = hankel mass (sample s i) (d+1) := by
  ext r c
  simp [observed,correlation,measured,hankel]

theorem bridge (D : Description) {i : ℕ} (hi : Decides i D.language) (s : Bool) (d : ℕ) :
    frequency d ∈ Shift.lowBand D s ↔ 0 < (observed s i d).det := by
  rw [Shift.identification D s hi,in_grid,observed_eq]
  exact hi.test _ _

theorem cycle_observation (C : Cycle) {i : ℕ} (hi : Decides i C.verifier.language) :
    (P encBits = NP encBits ↔ ∃ d, (observed false i d).det = 0) ∧
    (P encBits ≠ NP encBits ↔ ∀ d, 0 < (observed false i d).det) ∧
    (P encBits ≠ NP encBits ↔ ∀ d, ∃ M, 0 < minor false i d (cut M)) := by
  simp only [observed_eq]
  exact ⟨C.easy_iff.symm.trans (hi.hierarchy false).1,
    (not_congr C.easy_iff.symm).trans (hi.hierarchy false).2.1,
    (not_congr C.easy_iff.symm).trans (hi.hierarchy false).2.2⟩

end QGCT.Comparison
