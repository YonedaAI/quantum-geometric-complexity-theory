module

public import QGCT.Transport.Reach

/-!
# Extending a matched subspace by orthogonal projection
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Transport

open scoped InnerProductSpace ComplexConjugate
variable {V W Ω J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

variable {X Y : Ω → Module.End ℂ V}

/-- Every adjoint belongs to the list. The two lists can use different
indices to realize their own adjoints. -/
def StarClosed (X : Ω → Module.End ℂ V) :=
  ∀ i, ∃ j, X j = (X i).adjoint

theorem projection_commutes (hX : StarClosed X)
    (R : Submodule ℂ V) (hR : ∀ i v, v ∈ R → X i v ∈ R) (i : Ω) (v : V) :
    R.starProjection (X i v) = X i (R.starProjection v) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal (hR i _ (R.starProjection_apply_mem v))
  rw [← map_sub, Submodule.mem_orthogonal]
  intro u hu
  obtain ⟨j,hj⟩ := hX i
  rw [← LinearMap.adjoint_inner_left, ← hj]
  exact (R.mem_orthogonal _).mp (R.sub_starProjection_mem_orthogonal v) _ (hR j _ hu)

variable [AddCommGroup W] [Module ℂ W]

/-- The map for one orientation. Its value off the reachable space is
zero. No inverses are used outside the observed subspace. -/
theorem extend_orientation (hX : StarClosed X) (L R : W →ₗ[ℂ] V)
    (hi : Function.Injective L)
    (hc : ∀ i w, ∃ y, L y = X i (L w) ∧ R y = Y i (R w)) :
    ∃ A : Module.End ℂ V, (∀ i v, A (X i v) = Y i (A v)) ∧ ∀ w, A (L w) = R w := by
  let M := LinearMap.range L
  let B : V →ₗ[ℂ] W := (LinearEquiv.ofInjective L hi).symm.toLinearMap.comp
    M.orthogonalProjectionOnto.toLinearMap
  have projected (v : V) : L (B v) = M.starProjection v :=
    LinearEquiv.ofInjective_symm_apply L (h:=hi) (M.orthogonalProjectionOnto v)
  have stable (i : Ω) (v : V) (hv : v ∈ M) : X i v ∈ M := by
    obtain ⟨w,rfl⟩ := hv
    obtain ⟨y,hy,_⟩ := hc i w
    exact ⟨y,hy⟩
  refine ⟨R.comp B,?_,?_⟩
  · intro i v
    obtain ⟨y,hy,he⟩ := hc i (B v)
    have eu : B (X i v) = y := hi (by
      rw [projected, projection_commutes hX M stable, hy, projected])
    exact (congrArg R eu).trans he
  · intro w
    have h : B (L w) = w := hi ((projected _).trans
      (Submodule.starProjection_eq_self_iff.mpr ⟨w,rfl⟩))
    exact congrArg R h

/-- Opposite orientations are obtained on exactly the same relation. -/
theorem two_maps {D : Submodule ℂ (V × V)} (hX : StarClosed X) (hY : StarClosed Y)
    (hc : Closed X Y D) (hd : Clean D) :
    (∃ A : Module.End ℂ V, (∀ i v, A (X i v) = Y i (A v)) ∧ ∀ p : D, A p.val.1 = p.val.2) ∧
    (∃ B : Module.End ℂ V, (∀ i v, B (Y i v) = X i (B v)) ∧ ∀ p : D, B p.val.2 = p.val.1) := by
  constructor
  · exact extend_orientation (Y:=Y) hX (first D) (second D) hd.1
      (fun i p => ⟨⟨_,hc i p.val p.property⟩,rfl,rfl⟩)
  · exact extend_orientation (Y:=X) hY (second D) (first D) hd.2
      (fun i p => ⟨⟨_,hc i p.val p.property⟩,rfl,rfl⟩)
end QGCT.Transport
