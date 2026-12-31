module

public import QGCT.Intersection.Variance

/-!
# A point with small conditional error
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

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty J] [DecidableEq I]

theorem small_pin [FiniteDimensional 𝕜 H] [Nonempty I] {c : ℝ}
    {f : (I → J) → End 𝕜 H} (hf : ∀ x, (f x).IsSymmetricProjection) (hc : ∀ x, tr (f x) = c) :
    ∃ (i : I) (a : J),
      (Fintype.card I : ℝ) * tr (variation f i a * variation f i a) ≤ c := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ (variance f) univ_nonempty
  obtain ⟨a,_,ha⟩ := exists_min_image univ
    (fun b => tr (variation f i b * variation f i b)) univ_nonempty
  refine ⟨i,a,?_⟩
  have he := Finset.expect_le_expect (s:=univ) fun b hb => ha b hb
  rw [Fintype.expect_const] at he
  have hv : tr (variation f i a * variation f i a) ≤ variance f i := he
  refine le_trans ?_ (total_variance f hf hc)
  calc
    _ = ∑ _j : I, tr (variation f i a * variation f i a) := by simp
    _ ≤ _ := sum_le_sum fun j hj => hv.trans (hi j hj)
end QGCT.Intersection
