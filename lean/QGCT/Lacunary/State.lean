module

public import QGCT.Lacunary.Occurrences

/-!
# Realization of arbitrary address distributions by unit vectors
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter Topology
open scoped Classical
open QGCT.Spectral QGCT.Comparison

open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform

open QGCT.Torsion
namespace QGCT.Lacunary

open QGCT.Uniform.Level
open scoped InnerProductSpace ENNReal

structure Law where
  prob : ℕ → ℝ
  nonneg : ∀ j, 0 ≤ prob j
  total : HasSum prob 1

namespace Law

variable (p : Law)

def wave (x : Word) : ℂ :=
  if x ∈ Set.range (fun j => ports (j,false)) then ↑(Real.sqrt (p.prob (index x.tail))) else 0

@[simp] theorem wave_port (j : ℕ) :
    p.wave (ports (j,false)) = ↑(Real.sqrt (p.prob j)) := by
  rw [wave,ite_eq_left (show ports (j,false) ∈ Set.range (fun j => ports (j,false))
    from ⟨j,rfl⟩),port,List.tail_cons,index_word]

theorem wave_mem : Memℓp p.wave 2 := by
  apply memℓp_gen
  rw [← (port_injective ports false).summable_iff (fun x hx => by rw [wave,ite_eq_right hx]; simp)]
  simp only [Function.comp_def,wave_port,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),ENNReal.toReal_ofNat,Real.rpow_ofNat,
    Real.sq_sqrt (p.nonneg _)]
  exact p.total.summable

def vector : Hilbert := ⟨p.wave,p.wave_mem⟩

theorem measured (s : Bool) (i n : ℕ) :
    ⟪p.vector,(effect s i ^ n) p.vector⟫_ℂ = ↑(moment p.prob (sample s i) n) := by
  rw [lp.inner_eq_tsum,← (port_injective ports false).tsum_eq]
  · rw [moment,Complex.ofReal_tsum]
    refine tsum_congr fun j => ?_
    rw [iterate,RCLike.inner_apply]
    change (↑(sample s i j ^ n) : ℂ) * p.wave (ports (j,false)) *
      starRingEnd ℂ (p.wave (ports (j,false))) = _
    rw [wave_port,Complex.conj_ofReal,mul_assoc,← sq,← Complex.ofReal_pow,
      Real.sq_sqrt (p.nonneg _),← Complex.ofReal_mul,mul_comm]
  intro x hx
  by_contra h
  apply hx
  change ⟪p.wave x,_⟫_ℂ = 0
  rw [wave,ite_eq_right h,inner_zero_left]

@[simp] theorem unit : ‖p.vector‖ = 1 := by
  have h := p.measured false 0 0
  simp only [pow_zero,moment,mul_one,p.total.tsum_eq,Complex.ofReal_one] at h
  change ⟪p.vector,p.vector⟫_ℂ = 1 at h
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),h]
  simp

theorem data (s : Bool) (i : ℕ) : Data p.prob (sample s i) :=
  ⟨p.nonneg,p.total.summable,fun _ => freq_nonneg _,fun _ => (freq_lt _).le⟩

end Law

def dyadic : Law := ⟨mass,fun j => (mass_pos j).le,normalized⟩

theorem dyadic_vector : dyadic.vector = state := rfl

def observe (v : Hilbert) (s : Bool) (i d : ℕ) :=
  signal (fun n => (⟪v,(effect s i ^ n) v⟫_ℂ).re) d

theorem output (p : Law) (s : Bool) (i d : ℕ) :
    HasSum (fun j => p.prob j * step (stream s i j) d) (observe p.vector s i d) := by
  simp only [observe,Law.measured,Complex.ofReal_re]
  have h := (Torsion.read (p.data s i) d).div_const 2
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  simpa only [step,← mul_div_assoc,stream,sample] using h

end QGCT.Lacunary
