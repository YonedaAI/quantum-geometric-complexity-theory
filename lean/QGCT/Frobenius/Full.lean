module

public import QGCT.Frobenius.Orbit

/-!
# A general determinant criterion for the orbit and price tests
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter
open scoped Classical
open QGCT.Spectral QGCT.Comparison QGCT.Periodic
open QGCT.Langlands.Arithmetic QGCT.TensorPricing QGCT.GeometricComplexity.Orbit

namespace QGCT.Frobenius


theorem full_iff {d : ℕ} {T : Matrix (Fin (d+1)) (Fin (d+1)) ℂ} :
    Detects T ↔ T.det ≠ 0 := by
  constructor
  · intro ht
    have hh : d < T.rank := lt_of_not_ge fun h =>
      ht.outside (mem_hull_of_rank (benchmark_mem d) (h.trans_eq (rank_benchmark d).symm))
    have hr : T.rank = Fintype.card (Fin (d+1)) :=
      le_antisymm (rank_le_card_height T) (by rw [Fintype.card_fin]; omega)
    exact isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det T).mp
      (mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr hr)))
  intro he
  have ht := rank_of_det_ne_zero he
  rw [Fintype.card_fin] at ht
  let p := GeometricComplexity.Orbit.minor (id : Fin (d+1) → _) id
  have hp : Separates (low d) T p := by
    refine ⟨fun A hA => minor_vanishes _ _ (Nat.lt_succ_of_le (Carries.lower hA)),?_⟩
    rw [show p = GeometricComplexity.Orbit.minor id id from rfl,at_minor,submatrix_id_id]
    exact he
  have lower (f) (hf : Separates (low d) T f) : d < f.totalDegree := by
    apply lt_of_eq_of_lt (rank_benchmark d).symm
    exact (hf.1 _ (benchmark_mem d)).degree (fun h => hf.2 (by rw [h,map_zero]))
  refine ⟨(congrArg (Carries T) ht).mp (carries_rank T),fun h => by have := Carries.lower h; omega,
    fun h => hp.2 (h p hp.1),?_,?_⟩
  · refine ⟨⟨p,hp,le_antisymm (minor_degree _ _) (lower _ hp)⟩,?_⟩
    rintro _ ⟨f,hf,rfl⟩
    exact lower f hf
  · intro E _ x y
    have hh := optimal_twoSitePrice x y T (by omega)
    rwa [twoSitePrice,ht] at hh

end QGCT.Frobenius
