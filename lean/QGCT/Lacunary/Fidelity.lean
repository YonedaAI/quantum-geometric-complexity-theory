module

public import QGCT.Lacunary.Normalized

/-!
# A uniform Hilbert distance bound to the dyadic state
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
open scoped InnerProductSpace

theorem Law.overlap (p q : Law) :
    HasSum (fun j => Real.sqrt (p.prob j) * Real.sqrt (q.prob j))
      (⟪p.vector,q.vector⟫_ℂ).re := by
  have h := lp.hasSum_inner (𝕜 := ℂ) p.vector q.vector
  rw [← (port_injective ports false).hasSum_iff] at h
  · refine (Complex.hasSum_re h).congr_fun fun j => ?_
    symm
    change (⟪p.wave (ports (j,false)),q.wave (ports (j,false))⟫_ℂ).re = _
    rw [wave_port,wave_port,RCLike.inner_apply,Complex.conj_ofReal,← Complex.ofReal_mul,
      Complex.ofReal_re,mul_comm]
  intro x hx
  change ⟪p.wave x,q.wave x⟫_ℂ = 0
  rw [wave,ite_eq_right hx,inner_zero_left]

theorem Law.distance {p q : Law} (M : ℕ) (h : ∀ j < M, p.prob j = q.prob j) :
    ‖p.vector-q.vector‖ ^ 2 ≤ 2 * (1 - ∑ j ∈ range M, q.prob j) := by
  have he := sum_le_hasSum (range M) (fun _ _ => by positivity) (p.overlap q)
  have he' : ∑ j ∈ range M, q.prob j ≤ (⟪p.vector,q.vector⟫_ℂ).re := by
    refine le_trans (le_of_eq ?_) he
    exact sum_congr rfl fun j hj => by
      rw [h j (mem_range.mp hj),← sq,Real.sq_sqrt (q.nonneg _)]
  rw [norm_sub_sq (𝕜 := ℂ),Law.unit,Law.unit]
  change (1:ℝ)^2 - 2 * (⟪p.vector,q.vector⟫_ℂ).re + 1^2 ≤ _
  linarith

theorem distance (M : ℕ) : ‖(tilted M).vector - state‖ ^ 2 ≤ 2 * (1/2:ℝ)^M := by
  have ht := ((hasSum_nat_add_iff' M).mpr normalized).unique (tail M)
  rw [← ht]
  exact Law.distance (p := tilted M) (q := dyadic) M (fun _ => preserved M)

theorem near : Tendsto (fun M => (tilted M).vector) atTop (𝓝 state) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have hx := ((h.const_mul 2).sqrt)
  rw [mul_zero,Real.sqrt_zero] at hx
  refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_) hx
  exact (Real.le_sqrt_of_sq_le (distance M))

end QGCT.Lacunary
