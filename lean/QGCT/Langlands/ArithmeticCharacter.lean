module

public import QGCT.Langlands.ArithmeticRecognition
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Character recognition for finite constant-field representations

The Fourier average of the powers of an operator of order dividing
`m` projects onto its specified eigenspace. Tracing this projection
recovers all eigenspace dimensions. Thus the affine L-series and the
finite list of traces at Frobenius powers determine one another.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset FiniteField

namespace QGCT.Langlands.Arithmetic

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {m : ℕ}

/-- The character-weighted average over the cyclic group. -/
def spectralAverage (f : Module.End ℂ V) (m : ℕ) (μ : ℂ) : Module.End ℂ V :=
  (m : ℂ)⁻¹ • ∑ j ∈ range m, (μ⁻¹ • f) ^ j

theorem spectralAverage_isProj {f : Module.End ℂ V} (hm : m ≠ 0) (hf : f ^ m = 1)
    {μ : ℂ} (hμ : μ ^ m = 1) :
    LinearMap.IsProj (f.eigenspace μ) (spectralAverage f m μ) := by
  have h0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_pow hm] at hμ
    exact zero_ne_one hμ
  let T := μ⁻¹ • f
  have hT : T ^ m = 1 := by
    rw [show T = μ⁻¹ • f from rfl, smul_pow, hf, inv_pow, hμ, inv_one, one_smul]
  have hp : T * spectralAverage f m μ = spectralAverage f m μ := by
    have hg := mul_geom_sum T m
    rw [hT, sub_self, sub_mul, one_mul, sub_eq_zero] at hg
    rw [spectralAverage, mul_smul_comm, hg]
  constructor
  · intro x
    have he := DFunLike.congr_fun hp x
    rw [mul_apply_eq_comp] at he
    exact Module.End.mem_eigenspace_iff.mpr ((inv_smul_eq_iff₀ h0).mp he)
  · intro x hx
    have hfix : T x = x := by
      change μ⁻¹ • f x = x
      rw [Module.End.mem_eigenspace_iff.mp hx, inv_smul_smul₀ h0]
    have hit (j : ℕ) : (T ^ j) x = x := by
      induction j with
      | zero => rw [pow_zero, one_apply_eq_self]
      | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih, hfix]
    change ((m : ℂ)⁻¹ • ∑ j ∈ range m, T ^ j) x = x
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    simp_rw [hit]
    rw [sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm)]

theorem eigenspace_bot_of_not_root {f : Module.End ℂ V} (hf : f ^ m = 1)
    {μ : ℂ} (hμ : μ ^ m ≠ 1) : f.eigenspace μ = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  by_contra hn
  have hev : f.HasEigenvector μ x := ⟨hx,hn⟩
  have he := hev.pow_apply m
  rw [hf, one_apply_eq_self] at he
  exact hμ (smul_left_injective ℂ hn (he.symm.trans (one_smul ℂ x).symm))

variable [FiniteDimensional ℂ V]

/-- A finite Fourier inversion formula for eigenvalue multiplicity. -/
theorem finrank_eigenspace_of_pow {f : Module.End ℂ V} (hm : m ≠ 0) (hf : f ^ m = 1)
    {μ : ℂ} (hμ : μ ^ m = 1) :
    (Module.finrank ℂ (f.eigenspace μ) : ℂ) =
      (m : ℂ)⁻¹ * ∑ j ∈ range m, μ⁻¹ ^ j * LinearMap.trace ℂ V (f ^ j) := by
  rw [← (spectralAverage_isProj hm hf hμ).trace, spectralAverage, map_smul, map_sum]
  simp only [smul_pow, map_smul, smul_eq_mul]

theorem equiv_of_traces {f g : Module.End ℂ V} (hm : m ≠ 0) (hf : f ^ m = 1) (hg : g ^ m = 1)
    (h : ∀ j < m, LinearMap.trace ℂ V (f ^ j) = LinearMap.trace ℂ V (g ^ j)) :
    ∃ T : V ≃ₗ[ℂ] V, T.toLinearMap ∘ₗ f = g ∘ₗ T.toLinearMap := by
  have hs (u : Module.End ℂ V) (hu : u ^ m = 1) : u.IsSemisimple := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr hm) one_ne_zero).squarefree
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hu, map_one, sub_self]
  refine semisimple_equiv_of_eigenspaces (hs f hf) (hs g hg) fun μ => ?_
  by_cases hμ : μ ^ m = 1
  · apply Nat.cast_injective (R := ℂ)
    rw [finrank_eigenspace_of_pow hm hg hμ, finrank_eigenspace_of_pow hm hf hμ]
    exact congrArg _ (sum_congr rfl fun j hj => congrArg _ (h j (mem_range.mp hj)).symm)
  · rw [eigenspace_bot_of_not_root hg hμ, eigenspace_bot_of_not_root hf hμ]

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem isConj_iff_traces (hm : m ≠ 0) {A B : GL W ℂ} (ha : A ^ m = 1) (hb : B ^ m = 1) :
    IsConj A B ↔ ∀ j < m, (A ^ j).val.trace = (B ^ j).val.trace := by
  constructor
  · rw [isConj_iff]
    rintro ⟨U,rfl⟩ j _
    rw [← MulAut.conj_apply, ← map_pow, MulAut.conj_apply, Units.val_mul, Units.val_mul,
      Matrix.trace_units_conj]
  · intro h
    have hp (U : GL W ℂ) (hu : U ^ m = 1) :
        (U.val.mulVecLin : Module.End ℂ (W → ℂ)) ^ m = 1 := by
      rw [← Matrix.mulVecLin_pow, ← Units.val_pow_eq_pow_val, hu, Units.val_one]
      exact Matrix.mulVecLin_one
    obtain ⟨T,hT⟩ := equiv_of_traces hm (hp A ha) (hp B hb) (by
      intro j hj
      rw [← Matrix.mulVecLin_pow, ← Matrix.mulVecLin_pow, Matrix.trace_mulVecLin_eq,
        Matrix.trace_mulVecLin_eq, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val]
      exact h j hj)
    exact isConj_of_intertwiner (q := 1) one_ne_zero T (by simpa only [one_smul] using hT)

variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem affineL_eq_iff_frob_traces (m : ℕ) [NeZero m]
    (ρ σ : Gal(Extension k p m / k) →* GL W ℂ) :
    affineL (Nat.card k) (ρ (frob k p m)).val =
      affineL (Nat.card k) (σ (frob k p m)).val ↔
    ∀ j < m, (ρ (frob k p m ^ j)).val.trace = (σ (frob k p m ^ j)).val.trace := by
  have h (τ : Gal(Extension k p m / k) →* GL W ℂ) : τ (frob k p m) ^ m = 1 := by
    have hp := pow_orderOf_eq_one (frob k p m)
    rw [frob_order] at hp
    rw [← map_pow, hp, map_one]
  rw [affineL_eq_iff_isConj Nat.card_pos.ne' (NeZero.ne m) (h ρ) (h σ),
    isConj_iff_traces (NeZero.ne m) (h ρ) (h σ)]
  simp only [map_pow]

end QGCT.Langlands.Arithmetic
