module

public import QGCT.Intersection.WheelTrace
public import QGCT.Intersection.Necessity

/-!
# A dimension-free square-root obstruction for uniform ranks
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Intersection

open Contextual

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {P Q D M S : End 𝕜 H} {δ η : ℝ}

variable [FiniteDimensional 𝕜 H]

theorem ternary_bound {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    (L : ProjectiveLift (I × Fin 3) 𝕜 H δ)
    (hz : L.obs ∅ = 0) {c : ℝ} (hc : 0 < c)
    (hf : ∀ w, tr (sample L w) = c)
    (hg : ∀ i b, tr (cell L i b) = c) :
    Real.sqrt (Fintype.card I)*(sharp^2-δ^2) ≤ 2 := by
  have hi : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos (α:=I)
  have hr := Real.sqrt_nonneg (Fintype.card I)
  by_cases hδ : δ ≤ sharp
  · have hs := Wheel.two_scales L hz hf hg hr hδ
    rw [Real.sq_sqrt hi.le] at hs
    apply le_of_mul_le_mul_left _ (mul_pos hi hc)
    linarith only [hs]
  have hs : sharp^2-δ^2 ≤ 0 := by nlinarith [sharp_pos]
  exact (mul_nonpos_of_nonneg_of_nonpos hr hs).trans (by norm_num)

theorem wheel_grid {X I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    (L : ProjectiveLift X 𝕜 H δ) (j : I × Fin 3 ↪ X) {c : ℕ}
    (hz : L.rank ∅ = 0) (hc : 0 < c)
    (hx : ∀ x, L.rank (j '' graph x) = c)
    (hy : ∀ i a, L.rank {j (i,a)} = c) :
    Real.sqrt (Fintype.card I)*(sharp^2-δ^2) ≤ 2 := by
  have h0 : L.obs ∅ = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
  refine ternary_bound (restrict L j) ?_ (by exact_mod_cast hc : 0 < (c:ℝ)) ?_ ?_
  · change L.obs (j '' ∅) = 0
    rwa [Set.image_empty]
  · intro x
    rw [tr_proj ((restrict L j).project _)]
    exact congrArg Nat.cast (hx x)
  · intro i a
    rw [tr_proj ((restrict L j).project _)]
    change (L.rank (j '' {(i,a)}) : ℝ) = _
    rw [Set.image_singleton,hy]

theorem wheel_lower {X : Type*} [Fintype X] (L : ProjectiveLift X 𝕜 H δ)
    {c : ℕ} (hz : L.rank ∅ = 0) (hc : 0 < c)
    (hf : ∀ A : Set X, A.Nonempty → L.rank A = c) :
    Real.sqrt (Fintype.card X / 3 : ℕ)*(sharp^2-δ^2) ≤ 2 := by
  let k := Fintype.card X / 3
  by_cases hk : k = 0
  · change Real.sqrt (k:ℝ) * _ ≤ 2
    simp [hk]
  have : NeZero k := ⟨hk⟩
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin k × Fin 3) (β:=X)
    (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; exact Nat.div_mul_le_self _ 3)
  have he := wheel_grid L j hz hc
    (fun x => hf _ (Set.Nonempty.image j ⟨(0,x 0),rfl⟩)) (fun i a => hf _ (Set.singleton_nonempty _))
  rwa [Fintype.card_fin] at he
end QGCT.Intersection
