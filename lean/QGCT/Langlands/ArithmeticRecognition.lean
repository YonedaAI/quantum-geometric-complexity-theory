module

public import QGCT.Langlands.ArithmeticLSeries
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Recognition of constant-field parameters

The full affine L-series of a finite constant-field representation
determines its isomorphism class. The proof reads off the characteristic
polynomial of the scaled Frobenius and matches the eigenspaces. The
finite-order hypothesis ensures semisimplicity over the complex numbers.
The same change of basis then intertwines every Galois element.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix FiniteField PowerSeries

namespace QGCT.Langlands.Arithmetic

/-- Matching all eigenspace dimensions gives an intertwining equivalence
for semisimple operators. -/
theorem semisimple_equiv_of_eigenspaces {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {f g : Module.End ℂ V}
    (hf : f.IsSemisimple) (hg : g.IsSemisimple)
    (hμ : ∀ μ, Module.finrank ℂ (g.eigenspace μ) = Module.finrank ℂ (f.eigenspace μ)) :
    ∃ T : V ≃ₗ[ℂ] V, T.toLinearMap ∘ₗ f = g ∘ₗ T.toLinearMap := by
  classical
  have hdf : DirectSum.IsInternal (fun μ => f.eigenspace μ) :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨f.eigenspaces_iSupIndep, hf.iSup_eigenspace_eq_top⟩
  have hdg : DirectSum.IsInternal (fun μ => g.eigenspace μ) :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨g.eigenspaces_iSupIndep, hg.iSup_eigenspace_eq_top⟩
  let vf := fun μ => Module.finBasis ℂ (f.eigenspace μ)
  let vg := fun μ => Module.finBasisOfFinrankEq ℂ (g.eigenspace μ) (hμ μ)
  let bf := hdf.collectedBasis vf
  let bg := hdg.collectedBasis vg
  refine ⟨bf.equiv bg (Equiv.refl _), bf.ext fun i => ?_⟩
  have hi : f (bf i) = i.1 • bf i :=
    Module.End.mem_eigenspace_iff.mp (hdf.collectedBasis_mem vf i)
  have hj : g (bg i) = i.1 • bg i :=
    Module.End.mem_eigenspace_iff.mp (hdg.collectedBasis_mem vg i)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hi, map_smul,
    Module.Basis.equiv_apply, Equiv.refl_apply, hj]

/-- Two semisimple complex operators with the same characteristic
polynomial have an intertwining linear equivalence. -/
theorem semisimple_equiv_of_charpoly {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {f g : Module.End ℂ V}
    (hf : f.IsSemisimple) (hg : g.IsSemisimple) (he : f.charpoly = g.charpoly) :
    ∃ T : V ≃ₗ[ℂ] V, T.toLinearMap ∘ₗ f = g ∘ₗ T.toLinearMap := by
  refine semisimple_equiv_of_eigenspaces hf hg fun μ => ?_
  rw [← hg.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
    ← hf.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
    LinearMap.finrank_maxGenEigenspace_eq, LinearMap.finrank_maxGenEigenspace_eq, he]

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem affineL_eq_iff_charpoly (q : ℕ) (A B : Matrix W W ℂ) :
    affineL q A = affineL q B ↔ ((q : ℂ) • A).charpoly = ((q : ℂ) • B).charpoly := by
  have hh : affineL q A = affineL q B ↔ affineDenominator q A = affineDenominator q B := by
    constructor
    · intro h
      have hu : IsUnit (affineL q A) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, affineL, constantCoeff_inv,
          constant_affineDenominator, inv_one]
        exact isUnit_one
      apply hu.mul_left_cancel
      conv_rhs => rw [h]
      exact (PowerSeries.inv_mul_cancel _ (by simp)).trans
        (PowerSeries.inv_mul_cancel _ (by simp)).symm
    · exact fun h => congrArg Inv.inv h
  rw [hh, affineDenominator_eq_charpolyRev, affineDenominator_eq_charpolyRev,
    (Polynomial.coe_injective ℂ).eq_iff, ← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly,
    Polynomial.reverse, Polynomial.reverse, Matrix.charpoly_natDegree_eq_dim,
    Matrix.charpoly_natDegree_eq_dim]
  constructor
  · intro h
    have ht := congrArg (Polynomial.reflect (Fintype.card W)) h
    rwa [Polynomial.reflect_reflect, Polynomial.reflect_reflect] at ht
  · exact fun h => congrArg _ h

/-- Coefficients through the matrix size suffice even without finite order. -/
theorem affineL_eq_iff_coeff (q : ℕ) (A B : Matrix W W ℂ) :
    affineL q A = affineL q B ↔
      ∀ n ≤ Fintype.card W, coeff n (affineL q A) = coeff n (affineL q B) := by
  refine ⟨fun he _ _ => congrArg _ he, fun h => ?_⟩
  have hz (M : Matrix W W ℂ) (n : ℕ) (hn : Fintype.card W < n) :
      coeff n (affineDenominator q M) = 0 := by
    rw [affineDenominator_eq_charpolyRev, Polynomial.coeff_coe, ← Matrix.reverse_charpoly]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    exact lt_of_le_of_lt (Polynomial.reverse_natDegree_le _)
      (by rw [Matrix.charpoly_natDegree_eq_dim]; exact hn)
  apply congrArg Inv.inv
  ext n
  by_cases hn : n ≤ Fintype.card W
  · exact coeff_reciprocal (PowerSeries.mul_inv_cancel _ (by simp))
      (PowerSeries.mul_inv_cancel _ (by simp)) n (fun i hi => h i (hi.trans hn))
  · rw [hz _ _ (lt_of_not_ge hn), hz _ _ (lt_of_not_ge hn)]

/-- Finite order implies that the scaled matrix is annihilated by a
separable binomial. -/
theorem semisimple_scaled {A : GL W ℂ} {m : ℕ} (hm : m ≠ 0) (ha : A ^ m = 1)
    {q : ℂ} (hq : q ≠ 0) : Module.End.IsSemisimple (q • A.val).mulVecLin := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (q ^ m) (Nat.cast_ne_zero.mpr hm)
      (pow_ne_zero m hq)).squarefree
  rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, sub_eq_zero, ← Matrix.mulVecLin_pow,
    smul_pow, ← Units.val_pow_eq_pow_val, ha, Units.val_one]
  change Matrix.toLinAlgEquiv' (q ^ m • (1 : Matrix W W ℂ)) = _
  rw [map_smul, map_one]

theorem affineL_conjugate (q : ℕ) (A U : GL W ℂ) :
    affineL q (U * A * U⁻¹).val = affineL q A.val := by
  rw [affineL_eq_iff_charpoly, Units.val_mul, Units.val_mul, Matrix.GeneralLinearGroup.coe_inv,
    ← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.charpoly_units_conj]

theorem isConj_of_intertwiner {A B : GL W ℂ} {q : ℂ} (hq' : q ≠ 0)
    (T : (W → ℂ) ≃ₗ[ℂ] (W → ℂ))
    (hT : T.toLinearMap ∘ₗ (q • A.val).mulVecLin = (q • B.val).mulVecLin ∘ₗ T.toLinearMap) :
    IsConj A B := by
  let U := Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv T)
  have hu : U.val.mulVecLin = T.toLinearMap := by
    rw [← Matrix.GeneralLinearGroup.coe_toLin, show Matrix.GeneralLinearGroup.toLin U =
      LinearMap.GeneralLinearGroup.ofLinearEquiv T from MulEquiv.apply_symm_apply _ _]
    rfl
  rw [isConj_iff]
  refine ⟨U, ?_⟩
  suffices hh : U * A = B * U by rw [hh, mul_inv_cancel_right]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul]
  apply smul_right_injective (Matrix W W ℂ) hq'
  dsimp only
  rw [← Matrix.mul_smul, ← Matrix.smul_mul]
  apply Matrix.mulVecLin_injective
  rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, hu]
  exact hT

/-- Equality of affine L-series characterizes similarity for matrices
of finite order. -/
theorem affineL_eq_iff_isConj {q m : ℕ} (hq : q ≠ 0) (hm : m ≠ 0)
    {A B : GL W ℂ} (ha : A ^ m = 1) (hb : B ^ m = 1) :
    affineL q A.val = affineL q B.val ↔ IsConj A B := by
  rw [isConj_iff]
  constructor
  · intro he
    have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    obtain ⟨T,hT⟩ := semisimple_equiv_of_charpoly (semisimple_scaled hm ha hq')
      (semisimple_scaled hm hb hq') (by
        rw [Matrix.charpoly_mulVecLin, Matrix.charpoly_mulVecLin]
        exact (affineL_eq_iff_charpoly q A.val B.val).mp he)
    exact isConj_iff.mp (isConj_of_intertwiner hq' T hT)
  · rintro ⟨U,rfl⟩
    exact (affineL_conjugate q A U).symm

variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (m : ℕ) [NeZero m]

/-- Conjugacy at arithmetic Frobenius is simultaneous conjugacy. -/
theorem conjugate_iff_frob (ρ σ : Gal(Extension k p m / k) →* GL W ℂ) (U : GL W ℂ) :
    (∀ g, U * ρ g * U⁻¹ = σ g) ↔ U * ρ (frob k p m) * U⁻¹ = σ (frob k p m) := by
  constructor
  · exact fun h => h _
  · intro h
    have he : (MulAut.conj U).toMonoidHom.comp ρ = σ :=
      (MonoidHom.eq_iff_eq_on_generator (frob_generates k p m) _ _).mpr h
    exact fun g => DFunLike.congr_fun he g

/-- Global recognition for finite constant-field parameters. -/
theorem affineL_eq_iff_conjugate (ρ σ : Gal(Extension k p m / k) →* GL W ℂ) :
    affineL (Nat.card k) (ρ (frob k p m)).val =
      affineL (Nat.card k) (σ (frob k p m)).val ↔
    ∃ U : GL W ℂ, ∀ g, U * ρ g * U⁻¹ = σ g := by
  have h (τ : Gal(Extension k p m / k) →* GL W ℂ) : τ (frob k p m) ^ m = 1 := by
    have hp := pow_orderOf_eq_one (frob k p m)
    rw [frob_order] at hp
    rw [← map_pow, hp, map_one]
  rw [affineL_eq_iff_isConj Nat.card_pos.ne' (NeZero.ne m) (h ρ) (h σ), isConj_iff]
  exact exists_congr fun U => (conjugate_iff_frob k p m ρ σ U).symm

/-- Conjugate parameters have equal local factors at every degree. -/
theorem inverseFactor_conjugate (A U : GL W ℂ) (d : ℕ) :
    inverseFactor (U * A * U⁻¹).val d = inverseFactor A.val d := by
  let φ : Matrix W W ℂ →+* Matrix W W (PowerSeries ℂ) := PowerSeries.C.mapMatrix
  let V : GL W (PowerSeries ℂ) := Units.map φ.toMonoidHom U
  have hv : φ U.val = V.val := rfl
  have hi : φ (U⁻¹).val = (V⁻¹).val := rfl
  change (1 - (X : PowerSeries ℂ) ^ d • φ (U * A * U⁻¹).val).det =
    (1 - (X : PowerSeries ℂ) ^ d • φ A.val).det
  rw [Units.val_mul, Units.val_mul, map_mul, map_mul, hv, hi, ← Matrix.smul_mul,
    ← Matrix.mul_smul, ← Matrix.det_units_conj V (1 - (X : PowerSeries ℂ) ^ d • φ A.val),
    mul_sub, sub_mul, mul_one, show V.val * (V⁻¹).val = 1 from V.val_inv]

open scoped PowerSeries.WithPiTopology in
/-- In this family the global series retains all individual local factors. -/
theorem affineL_eq_iff_local (ρ σ : Gal(Extension k p m / k) →* GL W ℂ) :
    affineL (Nat.card k) (ρ (frob k p m)).val =
      affineL (Nat.card k) (σ (frob k p m)).val ↔
    ∀ P : Place k, inverseFactor (ρ (localFrob k p m P)).val (degree P) =
      inverseFactor (σ (localFrob k p m P)).val (degree P) := by
  constructor
  · intro h
    obtain ⟨U,hU⟩ := (affineL_eq_iff_conjugate k p m ρ σ).mp h
    intro P
    rw [← hU, inverseFactor_conjugate]
  · intro h
    rw [← (affine_parameter_inverse_hasProd k p m ρ).tprod_eq,
      ← (affine_parameter_inverse_hasProd k p m σ).tprod_eq]
    exact tprod_congr fun P => congrArg Inv.inv (h P)

end QGCT.Langlands.Arithmetic
