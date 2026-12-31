module

public import QGCT.BooleanSemantics.Flatten

/-!
# Canonical algebra sections of finite-order Boolean quotients

For positive `k`, reduction modulo the Boolean ideal from the quotient by its
`k`th power has a unique algebra section. To lift an arbitrary class one
substitutes lifted variables. For a Boolean-valued polynomial it suffices to
apply the two-gate operation at the output.
-/

@[expose] public section

noncomputable section

namespace QGCT.BooleanSemantics

open MvPolynomial
open Cslib.BitString (boolIdeal X_sq_sub_X_mem_boolIdeal)

variable {ι R : Type*} [CommRing R] {k : ℕ}

/-- The Boolean quotient. -/
abbrev CubeRing (ι R : Type*) [CommRing R] := MvPolynomial ι R ⧸ boolIdeal ι R

/-- The quotient recording all infinitesimal orders below `k`. -/
abbrev ThickCube (ι R : Type*) [CommRing R] (k : ℕ) :=
  MvPolynomial ι R ⧸ (boolIdeal ι R) ^ k

/-- Forget higher-order information. -/
def reduceCube (hk : 0 < k) : ThickCube ι R k →ₐ[R] CubeRing ι R :=
  Ideal.Quotient.factorₐ R (Ideal.pow_le_self hk.ne')

@[simp] theorem reduceCube_mk (hk : 0 < k) (p : MvPolynomial ι R) :
    reduceCube hk (Ideal.Quotient.mk ((boolIdeal ι R) ^ k) p) =
      Ideal.Quotient.mk (boolIdeal ι R) p := rfl

theorem reduceCube_injective_on_idempotents (hk : 0 < k) {u v : ThickCube ι R k}
    (hu : IsIdempotentElem u) (hv : IsIdempotentElem v)
    (heq : reduceCube hk u = reduceCube hk v) : u = v := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [reduceCube_mk, reduceCube_mk] at heq
  exact Ideal.Quotient.eq.mpr (idempotent_lift_unique
    (idempotent_mk_iff.mp hu) (idempotent_mk_iff.mp hv) (Ideal.Quotient.eq.mp heq))

theorem flatten_mk_idempotent {p : MvPolynomial ι R} (hp : p ^ 2 - p ∈ boolIdeal ι R)
    {t : ℕ} (ht : k ≤ 2 ^ t) :
    IsIdempotentElem (Ideal.Quotient.mk ((boolIdeal ι R) ^ k) (flatten t p)) :=
  idempotent_mk_iff.mpr (Ideal.pow_le_pow_right ht (flatten_defect_mem hp t))

/-- The substitution of lifted variables in the thickened cube. -/
def liftVariables (ι R : Type*) [CommRing R] (k : ℕ) : MvPolynomial ι R →ₐ[R] ThickCube ι R k :=
  aeval fun i => Ideal.Quotient.mk ((boolIdeal ι R) ^ k) (flatten (Nat.clog 2 k) (X i))

theorem liftVariables_kills_boolIdeal (k : ℕ) :
    ∀ p ∈ boolIdeal ι R, liftVariables ι R k p = 0 := by
  suffices boolIdeal ι R ≤ RingHom.ker (liftVariables ι R k).toRingHom from
    fun _ h => this h
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change liftVariables ι R k (X i ^ 2 - X i) = 0
  rw [map_sub, map_pow, sub_eq_zero, liftVariables, aeval_X, sq]
  exact flatten_mk_idempotent (X_sq_sub_X_mem_boolIdeal ι R i)
    (Nat.le_pow_clog (by decide : 1 < 2) k)

/-- The canonical algebra lift from Boolean classes to classes modulo `I ^ k`. -/
def cubeSection (ι R : Type*) [CommRing R] (k : ℕ) : CubeRing ι R →ₐ[R] ThickCube ι R k :=
  Ideal.Quotient.liftₐ _ (liftVariables ι R k) (liftVariables_kills_boolIdeal k)

@[simp] theorem cubeSection_mk (k : ℕ) (p : MvPolynomial ι R) :
    cubeSection ι R k (Ideal.Quotient.mk (boolIdeal ι R) p) = liftVariables ι R k p := rfl

theorem reduceCube_comp_cubeSection (ι R : Type*) [CommRing R] (hk : 0 < k) :
    (reduceCube hk).comp (cubeSection ι R k) = AlgHom.id R (CubeRing ι R) := by
  apply Ideal.Quotient.algHom_ext R
  apply MvPolynomial.algHom_ext
  intro i
  change reduceCube hk (liftVariables ι R k (X i)) = Ideal.Quotient.mk (boolIdeal ι R) (X i)
  rw [liftVariables, aeval_X, reduceCube_mk, Ideal.Quotient.eq]
  exact flatten_sub_mem (X_sq_sub_X_mem_boolIdeal ι R i) _

@[simp] theorem reduceCube_cubeSection (hk : 0 < k) (p : CubeRing ι R) :
    reduceCube hk (cubeSection ι R k p) = p :=
  DFunLike.congr_fun (reduceCube_comp_cubeSection ι R hk) p

/-- The section is forced by the idempotent images of the variables. -/
theorem existsUnique_cubeSection (ι R : Type*) [CommRing R] (hk : 0 < k) :
    ∃! σ : CubeRing ι R →ₐ[R] ThickCube ι R k,
      (reduceCube hk).comp σ = AlgHom.id R (CubeRing ι R) := by
  refine ⟨cubeSection ι R k, reduceCube_comp_cubeSection ι R hk, ?_⟩
  intro σ hσ
  apply Ideal.Quotient.algHom_ext R
  apply MvPolynomial.algHom_ext
  intro i
  let u := Ideal.Quotient.mk (boolIdeal ι R) (X i)
  have hu : IsIdempotentElem u := idempotent_mk_iff.mpr (X_sq_sub_X_mem_boolIdeal ι R i)
  change σ u = cubeSection ι R k u
  apply reduceCube_injective_on_idempotents hk (hu.map _) (hu.map _)
  rw [reduceCube_cubeSection]
  exact DFunLike.congr_fun hσ u

/-- For an idempotent class, flattening a single representative at the output
realizes the same class as applying the section to every input. -/
theorem cubeSection_eq_flatten (hk : 0 < k) {p : MvPolynomial ι R}
    (hp : p ^ 2 - p ∈ boolIdeal ι R) {t : ℕ} (ht : k ≤ 2 ^ t) :
    cubeSection ι R k (Ideal.Quotient.mk (boolIdeal ι R) p) =
      Ideal.Quotient.mk ((boolIdeal ι R) ^ k) (flatten t p) := by
  apply reduceCube_injective_on_idempotents hk
    ((idempotent_mk_iff.mpr hp).map _) (flatten_mk_idempotent hp ht)
  rw [reduceCube_cubeSection, reduceCube_mk]
  exact (Ideal.Quotient.eq.mpr (flatten_sub_mem hp t)).symm

end QGCT.BooleanSemantics
