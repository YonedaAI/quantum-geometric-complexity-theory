module

public import QGCT.Factorization.Evaluation

/-!
# Compression to matrix rank preserves every individual vector bound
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

variable [FiniteDimensional ℝ H]

theorem projected_le (W : Submodule ℝ H) (v : H) :
    ‖W.orthogonalProjectionOnto v‖ ≤ ‖v‖ := by
  simpa only [one_mul] using W.orthogonalProjectionOnto.le_of_opNorm_le
    W.orthogonalProjectionOnto_norm_le v

/-- At a prescribed width the bound is imposed separately on every
individual left and right vector. -/
def Fits (A : Matrix I J ℝ) (r : ℕ) (s : I → ℝ) (t : J → ℝ) :=
  ∃ (u : I → Vectors (Fin r)) (v : J → Vectors (Fin r)),
    (∀ i j, ⟪u i, v j⟫ = A i j) ∧ (∀ i, ‖u i‖^2 ≤ s i) ∧ (∀ j, ‖v j‖^2 ≤ t j)

theorem compress [Fintype I] {u : I → H} {v : J → H}
    (h : ∀ i j, ⟪u i, v j⟫ = A i j) :
    Fits A A.rank (fun i => ‖u i‖^2) (fun j => ‖v j‖^2) := by
  let y := observed u v
  let W := visible y
  let b := stdOrthonormalBasis ℝ W
  rw [← observed_rank h]
  refine ⟨fun i => b.repr (W.orthogonalProjectionOnto (probe u i)),
    fun j => b.repr (probe y j), ?_, ?_, ?_⟩
  · intro i j
    rw [LinearIsometryEquiv.inner_map_map,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    change ⟪probe u i, (visible u).orthogonalProjectionOnto (v j)⟫ = A i j
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact h _ _
  · intro i
    rw [LinearIsometryEquiv.norm_map]
    have hh := projected_le W (probe u i)
    exact pow_le_pow_left₀ (norm_nonneg _) hh 2
  intro j
  rw [LinearIsometryEquiv.norm_map, ← Submodule.norm_coe]
  exact pow_le_pow_left₀ (norm_nonneg _) (projected_le (visible u) (v j)) 2

variable {s : I → ℝ} {t : J → ℝ}

theorem Fits.relax {a : I → ℝ} {b : J → ℝ} (h : Fits A r s t)
    (hs : ∀ i, s i ≤ a i) (ht : ∀ j, t j ≤ b j) : Fits A r a b := by
  obtain ⟨u,v,he,hu,hv⟩ := h
  exact ⟨u,v,he,fun i => (hu i).trans (hs i),fun j => (hv j).trans (ht j)⟩

theorem Budget.rank [Fintype I] (h : Budget A B) :
    Fits A A.rank (fun _ => B) (fun _ => B) := by
  obtain ⟨_, _, _, _, he, hu, hv⟩ := h
  exact (compress he).relax hu hv
end QGCT.Factorization
