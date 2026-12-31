module

public import QGCT.Masking.QueryVectorMatrix

/-!
# A binary column space can be read with overhead linear in its rank
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

theorem Mode.price_le (q : Mode) (S : Pool n) : maximumPrice S ≤ q.cost S := by
  cases q with
  | gates => exact maximum_cost S
  | prices => exact Nat.le_ceil _

theorem binary_basis (F : BitString n → BitString j) :
    ∃ G : BitString n → BitString (binary F).rank, coordinates G ⊆ coordinates F ∧
      LinearMap.range (binary G).mulVecLin = LinearMap.range (binary F).mulVecLin := by
  obtain ⟨ι,a,ha,hs,hi⟩ := exists_linearIndependent' (ZMod 2) (binary F).col
  let := Fintype.ofInjective a ha
  have hc : Fintype.card ι = (binary F).rank := by
    rw [← finrank_span_eq_card hi,hs,Matrix.finrank_span_range_col]
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun x i => F x (a (e i)),?_,?_⟩
  · rintro f ⟨i,rfl⟩
    exact ⟨a (e i),rfl⟩
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
  change Submodule.span (ZMod 2) (Set.range (((binary F).col ∘ a) ∘ e)) = _
  rw [e.surjective.range_comp,hs]

theorem binary_rank (F : BitString n → BitString j) : (binary F).rank ≤ (coordinates F).ncard := by
  rw [← Matrix.finrank_span_range_col]
  apply (finrank_span_le_ncard _ (Set.finite_range _)).trans
  apply le_trans _ (Set.ncard_image_le (s:=coordinates F) (f:=fun f => bit ∘ f))
  refine Set.ncard_le_ncard ?_
  rintro g ⟨i,rfl⟩
  exact ⟨_,⟨i,rfl⟩,rfl⟩

theorem project_size (z : Fin j → ZMod 2) : size (project z) ≤ 6*(j+1) := by
  by_cases hz : z = 0
  · rw [hz,show project (0 : Fin j → ZMod 2) = Noise.emptyTable j by
      funext x;simp [project,Noise.emptyTable]]
    exact (zero_size j).trans (by omega)
  exact (project_component hz).size

theorem column_cheap (q : Mode) (F : BitString n → BitString j) (z : Fin j → ZMod 2) :
    Cheap (q.cost (coordinates F) + 6*((binary F).rank+1)) (project z ∘ F) := by
  obtain ⟨G,hG,hs⟩ := binary_basis F
  obtain ⟨w,hw⟩ : (binary F).mulVec z ∈ LinearMap.range (binary G).mulVecLin :=
    hs.symm ▸ (show (binary F).mulVec z ∈ LinearMap.range (binary F).mulVecLin from ⟨z,rfl⟩)
  have he : project z ∘ F = project w ∘ G := by
    funext x
    apply bit.injective
    rw [← binary_apply, ← binary_apply]
    exact congrFun hw.symm x
  rw [he,Cheap,Nat.cast_add]
  exact (maximum_singleton G _).trans (add_le_add
    ((q.price_le _).trans (Nat.cast_le.mpr (q.mono hG)))
    ((maximum_complexity _).trans (Nat.cast_le.mpr (project_size _))))

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
