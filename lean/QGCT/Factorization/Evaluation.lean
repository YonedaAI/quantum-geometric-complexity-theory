module

public import QGCT.Factorization.Projection

/-!
# The inner-product evaluation map identifies exactly the observable span
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Factorization

open scoped RealInnerProductSpace
variable {I J : Type} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {r : ℕ} {B : ℝ} {A : Matrix I J ℝ}

/-- Only the span of the left vectors is visible to the right vectors. -/
abbrev visible (u : I → H) := Submodule.span ℝ (Set.range u)

def probe (u : I → H) (i : I) : visible u :=
  ⟨u i, Submodule.subset_span (Set.mem_range_self _)⟩

def measurement (u : I → H) : visible u →ₗ[ℝ] (I → ℝ) :=
  LinearMap.pi (fun i => (innerₗ H (u i)).comp (visible u).subtype)

theorem measurement_injective (u : I → H) : Function.Injective (measurement u) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hm : ∀ x ∈ visible u, ⟪x,v.val⟫ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      exact congrFun hv i
    | zero => exact inner_zero_left _
    | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
    | smul a y _ hy => rw [real_inner_smul_left, hy, mul_zero]
  exact Subtype.ext (inner_self_eq_zero.mp (hm v.val v.property))

variable [FiniteDimensional ℝ H]

def observed (u : I → H) (v : J → H) (j : J) : visible u :=
  (visible u).orthogonalProjectionOnto (v j)

theorem observed_eq {u : I → H} {v : J → H}
    (h : ∀ i j, ⟪u i, v j⟫ = A i j) :
    measurement u ∘ observed u v = A.col := by
  ext j i
  change ⟪probe u i, (visible u).orthogonalProjectionOnto (v j)⟫ = A i j
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact h i j

theorem observed_rank [Fintype I] {u : I → H} {v : J → H}
    (h : ∀ i j, ⟪u i, v j⟫ = A i j) :
    finrank ℝ (visible (observed u v)) = A.rank := by
  have he := (Submodule.equivMapOfInjective (measurement u) (measurement_injective u)
    (Submodule.span ℝ (Set.range (observed u v)))).finrank_eq
  rw [Submodule.map_span, ← Set.range_comp, observed_eq h] at he
  exact he.trans A.finrank_span_range_col
end QGCT.Factorization
