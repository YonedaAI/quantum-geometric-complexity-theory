module

public import QGCT.Transfer.Projectors
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# From almost orthogonal lines to sequential tests

The tests for the complements of singletons are rank one. The test for the
full set may be a proper projector. All smaller events have zero test.
-/

@[expose] public section
noncomputable section

open Module InnerProductSpace

namespace QGCT

variable {X 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The linear map of the rank-one test for a unit vector. -/
def line (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 H] (u : H) : Module.End 𝕜 H :=
  (rankOne 𝕜 u u).toLinearMap

theorem line_apply (u v : H) : line 𝕜 u v = inner 𝕜 u v • u := rankOne_apply u u v

theorem line_project {u : H} (hu : ‖u‖ = 1) : (line 𝕜 u).IsSymmetricProjection :=
  isSymmetricProjection_rankOne_self hu

theorem line_self {u : H} (hu : ‖u‖ = 1) : line 𝕜 u u = u := by
  rw [line_apply, inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow, one_smul]

theorem line_rank {u : H} (hu : ‖u‖ = 1) : finrank 𝕜 (LinearMap.range (line 𝕜 u)) = 1 := by
  have hr : LinearMap.range (line 𝕜 u) = Submodule.span 𝕜 {u} := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨_, (line_apply _ _).symm⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact ⟨u, line_self hu⟩
  rw [hr]
  exact finrank_span_singleton (by intro h; simp [h] at hu)

theorem line_product {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (x : H) :
    ‖line 𝕜 u (line 𝕜 v x)‖ ≤ ‖inner 𝕜 u v‖ * ‖x‖ := by
  simp only [line_apply, inner_smul_right, norm_smul, norm_mul, hu, mul_one]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by simpa [hv] using norm_inner_le_norm (𝕜 := 𝕜) v x)
    (norm_nonneg _)

theorem line_loss_right (T : Module.End 𝕜 H) {u : H} (hu : ‖u‖ = 1) (x : H) :
    ‖line 𝕜 u x - T (line 𝕜 u x)‖ ≤ ‖u - T u‖ * ‖x‖ := by
  rw [line_apply, map_smul, ← smul_sub, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by simpa [hu] using norm_inner_le_norm (𝕜 := 𝕜) u x)
    (norm_nonneg _)

theorem line_loss_left {T : Module.End 𝕜 H} (ht : T.IsSymmetricProjection)
    {u : H} (hu : ‖u‖ = 1) (x : H) :
    ‖line 𝕜 u x - line 𝕜 u (T x)‖ ≤ ‖u - T u‖ * ‖x‖ := by
  rw [line_apply, line_apply, ← sub_smul, ← ht.isSymmetric u x, ← inner_sub_left,
    norm_smul, hu, mul_one]
  exact norm_inner_le_norm _ _

def except (i : X) : Set X := {i}ᶜ

theorem except_ne_univ (i : X) : except i ≠ Set.univ :=
  fun e => (show i ∉ except i from fun h => h rfl) (e.symm ▸ Set.mem_univ i)

theorem except_superset {i : X} {A : Set X} (h : except i ⊆ A) (ha : A ≠ Set.univ) :
    A = except i := by
  refine Set.Subset.antisymm (fun x hx he => ?_) h
  change x = i at he
  subst x
  apply ha
  apply Set.eq_univ_of_forall
  intro y
  by_cases hy : y = i
  · exact hy.symm ▸ hx
  exact h hy

theorem except_injective : Function.Injective (except (X := X)) := by
  intro i j e
  by_contra h
  have : i ∈ except j := h
  rw [← e] at this
  exact this rfl

/-- One central subspace, with lines near it and far from each other. -/
structure LineFamily (X 𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (δ : ℝ) where
  top : Module.End 𝕜 H
  project : top.IsSymmetricProjection
  vec : X → H
  unit (i) : ‖vec i‖ = 1
  nonneg : 0 ≤ δ
  loss (i) : ‖vec i - top (vec i)‖ ≤ δ
  overlap (i j) : i ≠ j → ‖inner 𝕜 (vec i) (vec j)‖ ≤ δ

namespace LineFamily

variable {δ : ℝ} (F : LineFamily X 𝕜 H δ)

open Classical in
def obs (A : Set X) : Module.End 𝕜 H :=
  if A = Set.univ then F.top else
    if h : ∃ i, A = except i then line 𝕜 (F.vec h.choose) else 0

@[simp] lemma full : F.obs Set.univ = F.top := by simp [obs]

@[simp] lemma coatom (i : X) : F.obs (except i) = line 𝕜 (F.vec i) := by
  have hi : ∃ j, except i = except j := ⟨i, rfl⟩
  unfold obs
  rw [ite_eq_right (except_ne_univ i), dite_eq_left hi, ← except_injective hi.choose_spec]

lemma other {A : Set X} (ha : A ≠ Set.univ) (h : ¬ ∃ i, A = except i) : F.obs A = 0 := by
  unfold obs
  rw [ite_eq_right ha, dite_eq_right h]

lemma test (A : Set X) : (F.obs A).IsSymmetricProjection := by
  by_cases ha : A = Set.univ
  · rw [ha, full]; exact F.project
  by_cases h : ∃ i, A = except i
  · obtain ⟨i, rfl⟩ := h
    rw [coatom]
    exact line_project (F.unit i)
  rw [F.other ha h]
  exact ⟨by change (0 : Module.End 𝕜 H) * 0 = 0; simp, fun x y => by simp⟩

lemma intersection {A B : Set X} (ha : A ≠ Set.univ) (hb : B ≠ Set.univ) (hne : A ≠ B) :
    F.obs (A ∩ B) = 0 := by
  apply F.other
  · intro he
    exact ha (Set.eq_univ_of_univ_subset (he ▸ Set.inter_subset_left (s := A) (t := B)))
  rintro ⟨i, hi⟩
  have h : except i ⊆ A ∩ B := hi.ge
  exact hne ((except_superset (h.trans Set.inter_subset_left) ha).trans
      (except_superset (h.trans Set.inter_subset_right) hb).symm)

lemma defect (A B : Set X) (x : H) : ‖F.obs (A ∩ B) x - F.obs A (F.obs B x)‖ ≤ δ * ‖x‖ := by
  have hn := mul_nonneg F.nonneg (norm_nonneg x)
  by_cases h : A = B
  · rw [h, Set.inter_self, Angles.fixed (F.test B) (LinearMap.mem_range_self _ _), sub_self,
      norm_zero]
    exact hn
  by_cases ha : A = Set.univ
  · rw [ha, Set.univ_inter, full]
    by_cases he : ∃ i, B = except i
    · obtain ⟨i, rfl⟩ := he
      rw [coatom]
      exact (line_loss_right F.top (F.unit i) x).trans
        (mul_le_mul_of_nonneg_right (F.loss i) (norm_nonneg x))
    rw [F.other (fun hb => h (ha.trans hb.symm)) he]
    simpa using hn
  by_cases hb : B = Set.univ
  · rw [hb, Set.inter_univ, full]
    by_cases he : ∃ i, A = except i
    · obtain ⟨i, rfl⟩ := he
      rw [coatom]
      exact (line_loss_left F.project (F.unit i) x).trans
        (mul_le_mul_of_nonneg_right (F.loss i) (norm_nonneg x))
    rw [F.other ha he]
    simpa using hn
  rw [F.intersection ha hb h, LinearMap.zero_apply, zero_sub, norm_neg]
  by_cases hA : ∃ i, A = except i
  · obtain ⟨i, rfl⟩ := hA
    by_cases hB : ∃ j, B = except j
    · obtain ⟨j, rfl⟩ := hB
      rw [coatom, coatom]
      exact (line_product (𝕜 := 𝕜) (F.unit i) (F.unit j) x).trans
        (mul_le_mul_of_nonneg_right (F.overlap i j (fun e => h (congrArg _ e))) (norm_nonneg x))
    rw [F.other hb hB]
    simpa using hn
  rw [F.other ha hA]
  simpa using hn

def toLift : ProjectiveLift X 𝕜 H δ where
  obs := F.obs
  project := F.test
  nonneg := F.nonneg
  defect := F.defect

end LineFamily

end QGCT
