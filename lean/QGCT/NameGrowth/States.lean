module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.NoncommRing

/-!
# Real Hilbert-space bounds for finite quantum response tables

Flatten the entries of each complex matrix. The real inner product of
the resulting vectors pairs a density matrix with any observable by
the real part of their trace product. The two squared norms are bounded
respectively by one and by the register dimension.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset
open scoped ComplexOrder InnerProductSpace

namespace QGCT.NameGrowth

variable {D : Type*} [Fintype D] {ρ A E : Matrix D D ℂ}

/-- Keep complex coordinates and take the underlying real inner product. -/
def vec (X : Matrix D D ℂ) : EuclideanSpace ℂ (D × D) :=
  WithLp.toLp 2 (fun p => X p.1 p.2)

theorem vec_inner_star (X Y : Matrix D D ℂ) :
    ⟪vec X,vec Y⟫_ℝ = (Xᴴ * Y).trace.re := by
  rw [Matrix.trace_mul_comm]
  simp [vec,PiLp.inner_apply,Complex.inner,Fintype.sum_prod_type,Matrix.trace,
    Matrix.mul_apply,Complex.re_sum]

theorem vec_inner (hρ : ρ.IsHermitian) (A : Matrix D D ℂ) :
    ⟪vec ρ,vec A⟫_ℝ = (ρ * A).trace.re := by
  rw [vec_inner_star,hρ.eq]

theorem vec_norm_sq (X : Matrix D D ℂ) :
    ‖vec X‖^2 = (Xᴴ * X).trace.re := by
  rw [←real_inner_self_eq_norm_sq,vec_inner_star]

open scoped MatrixOrder in
private theorem gram_factor (hρ : ρ.PosSemidef) :
    ∃ X : Matrix D D ℂ, ρ = Xᴴ * X := by
  classical
  obtain ⟨X,hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  exact ⟨X,hX⟩

section Frobenius

open scoped Matrix.Norms.Frobenius

private theorem frobenius_sq (X : Matrix D D ℂ) :
    ‖X‖^2 = (Xᴴ * X).trace.re := by
  rw [Matrix.trace_mul_comm,←Matrix.frobenius_norm_sq_eq_trace]
  change _ = ((‖X‖:ℂ)^2).re
  rw [←Complex.ofReal_pow,Complex.ofReal_re]

/-- Purity is bounded by the square of the total mass, also for
subnormalized states. -/
theorem purity_le (hρ : ρ.PosSemidef) : ‖vec ρ‖^2 ≤ ρ.trace.re^2 := by
  obtain ⟨X,hX⟩ := gram_factor hρ
  have hh := Matrix.frobenius_norm_mul Xᴴ X
  rw [Matrix.frobenius_norm_conjTranspose,←sq,frobenius_sq] at hh
  rw [vec_norm_sq,←frobenius_sq,hX]
  exact pow_le_pow_left₀ (norm_nonneg _) hh 2

end Frobenius

theorem state_norm (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ‖vec ρ‖^2 ≤ 1 := by
  simpa only [ht,Complex.one_re,one_pow] using purity_le hρ

variable [DecidableEq D]

theorem observable_norm (ha : A.IsHermitian) (hb : (1 - A * A).PosSemidef) :
    ‖vec A‖^2 ≤ (Fintype.card D:ℝ) := by
  have h := (Complex.nonneg_iff.mp hb.trace_nonneg).1
  rw [Matrix.trace_sub,Complex.sub_re,Matrix.trace_one,Complex.natCast_re] at h
  rw [vec_norm_sq,ha.eq]
  exact sub_nonneg.mp h

/-- The signed observable of a two-outcome measurement is a Hermitian
contraction. The two positive sandwiches sum to E minus its square. -/
theorem effect_observable (he : E.PosSemidef) (hf : (1-E).PosSemidef) :
    (2*E-1).IsHermitian ∧ (1 - (2*E-1) * (2*E-1)).PosSemidef := by
  constructor
  · rw [two_mul]
    exact (he.isHermitian.add he.isHermitian).sub Matrix.isHermitian_one
  have hp := (hf.conjTranspose_mul_mul_same E).add (he.conjTranspose_mul_mul_same (1-E))
  rw [he.isHermitian.eq,hf.isHermitian.eq] at hp
  let X := E * (1-E) * E + (1-E) * E * (1-E)
  have hh : 1 - (2*E-1) * (2*E-1) = (X+X)+(X+X) := by
    unfold X
    noncomm_ring
  rw [hh]
  exact (hp.add hp).add (hp.add hp)

/-- Directly pair the flattened vectors when E is the effect for a
positive answer. Its complement supplies the negative answer. -/
theorem effect_inner (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (E : Matrix D D ℂ) :
    ⟪vec ρ,vec (2*E-1)⟫_ℝ = 2 * (ρ * E).trace.re - 1 := by
  rw [vec_inner hρ.isHermitian,two_mul,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_one,
    Matrix.trace_sub,Matrix.trace_add,Complex.sub_re,Complex.add_re,ht,Complex.one_re,two_mul]

theorem effect_norm (he : E.PosSemidef) (hf : (1-E).PosSemidef) :
    ‖vec (2*E-1)‖^2 ≤ (Fintype.card D:ℝ) := by
  obtain ⟨ha,hb⟩ := effect_observable he hf
  exact observable_norm ha hb

end QGCT.NameGrowth
