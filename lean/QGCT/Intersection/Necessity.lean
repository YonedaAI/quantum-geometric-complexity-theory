module

public import QGCT.Intersection.Estimate

/-!
# A rank obstruction uniform over real and complex Hilbert spaces
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Module Finset

namespace QGCT.Intersection

variable {X I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u v w : H}

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] {δ : ℝ}

def restrict {Y : Type*} (L : ProjectiveLift X 𝕜 E δ) (j : Y ↪ X) :
    ProjectiveLift Y 𝕜 E δ where
  obs A := L.obs (j '' A)
  project _ := L.project _
  nonneg := L.nonneg
  defect A B x := by rw [Set.image_inter j.injective]; exact L.defect _ _ x

theorem grid {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (L : ProjectiveLift X 𝕜 E δ) (j : I × J ↪ X) {c : ℕ}
    (hz : L.rank ∅ = 0) (hc : 0 < c)
    (hx : ∀ x : I → J, L.rank (j '' graph x) = c)
    (hy : ∀ i : I, ∀ a : J, L.rank {j (i,a)} = c)
    {r : ℝ} (hr : 1 ≤ r) (hi : r^2 ≤ Fintype.card I)
    (hj : r*Fintype.card I ≤ Fintype.card J) :
    r*(sharp-δ) ≤ 6 := by
  have h0 : L.obs ∅ = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
  refine estimate (restrict L j) ?_ (by exact_mod_cast hc : 0 < (c:ℝ)) ?_ ?_ hr hi hj
  · change L.obs (j '' ∅) = 0
    rwa [Set.image_empty]
  · intro x
    rw [Contextual.tr_proj ((restrict L j).project _)]
    exact congrArg Nat.cast (hx x)
  · intro i a
    rw [Contextual.tr_proj ((restrict L j).project _)]
    change (L.rank (j '' {(i,a)}) : ℝ) = _
    rw [Set.image_singleton,hy]

theorem finite_necessity {t c : ℕ} (ht : 1 ≤ t)
    (L : ProjectiveLift X 𝕜 E δ) (j : Fin (t^2) × Fin (t^3) ↪ X)
    (hz : L.rank ∅ = 0) (hc : 0 < c)
    (hf : ∀ A : Set X, A.Nonempty → L.rank A = c) :
    (t:ℝ)*(sharp-δ) ≤ 6 := by
  have : NeZero t := ⟨by omega⟩
  refine grid L j hz hc ?_ (fun i a => hf _ (Set.singleton_nonempty _))
    (by exact_mod_cast ht) ?_ ?_
  · intro x
    exact hf _ (Set.Nonempty.image j ⟨(0,x 0),rfl⟩)
  · simp
  · simp only [Fintype.card_fin,Nat.cast_pow]
    exact le_of_eq (by ring)
end QGCT.Intersection
