module

public import QGCT.Tomography.Gram
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Factoring a positive table in exactly its rank
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset

namespace QGCT.Tomography

open QGCT.Rotor Matrix
open scoped ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open scoped MatrixOrder

abbrev Register (d : ℕ) := EuclideanSpace ℂ (Fin d)

variable {J : Type*} [Fintype J] {M : Matrix J J ℂ} {d : ℕ}

theorem represents (h : M.PosSemidef) :
    ∃ x : J → EuclideanSpace ℂ J, gram ℂ x = M := by
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  refine ⟨fun i => WithLp.toLp 2 (A.col i),?_⟩
  rw [hA,star_eq_conjTranspose]
  ext i j
  rw [gram_apply,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  rfl

def pad [FiniteDimensional ℂ E] (h : finrank ℂ E ≤ d) : E →ₗᵢ[ℂ] Register d :=
  (LinearIsometry.piLpExtendByZero 2 ℂ ℂ (Fin.castLEEmb h)).comp
    (stdOrthonormalBasis ℂ E).repr.toLinearIsometry

theorem fit {x : J → E} (h : (gram ℂ x).rank ≤ d) :
    ∃ y : J → Register d, gram ℂ y = gram ℂ x := by
  let F := Submodule.span ℂ (Set.range x)
  have : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let b (i : J) : F := ⟨x i,Submodule.subset_span ⟨i,rfl⟩⟩
  let f := pad (E := F) ((gram_rank x).ge.trans h)
  refine ⟨fun i => f (b i),?_⟩
  ext i j
  exact f.inner_map_map (b i) (b j)

theorem positive_rank :
    (∃ x : J → Register d, gram ℂ x = M) ↔ M.PosSemidef ∧ M.rank ≤ d := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨posSemidef_gram _ _,(limit x).trans (by simp [Register])⟩
  rintro ⟨hp,hr⟩
  obtain ⟨x,rfl⟩ := represents hp
  exact fit hr

end QGCT.Tomography
