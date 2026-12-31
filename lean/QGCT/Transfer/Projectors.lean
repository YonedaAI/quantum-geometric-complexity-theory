module

public import QGCT.Transfer.Compression
public import QGCT.Transfer.Angles

/-!
# Stable compression for sequential tests

The hypothesis compares the amplitude obtained by applying two tests in
sequence with the amplitude for their conjunction. No commutation, unitality,
or exact multiplicativity is assumed.
-/

@[expose] public section

noncomputable section

open Module

namespace QGCT

/-- A family of yes/no projective measurements indexed by semantic events. -/
structure ProjectiveLift (X : Type*) (𝕜 : Type*) (H : Type*) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (δ : ℝ) where
  obs : Set X → Module.End 𝕜 H
  project (A) : (obs A).IsSymmetricProjection
  nonneg : 0 ≤ δ
  defect (A B) (x : H) : ‖obs (A ∩ B) x - obs A (obs B x)‖ ≤ δ * ‖x‖

namespace ProjectiveLift

open Angles

variable {X 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {δ : ℝ} (L : ProjectiveLift X 𝕜 H δ)

def rank (A : Set X) : ℕ := finrank 𝕜 (LinearMap.range (L.obs A))

theorem gap {A B : Set X} (h : A ⊆ B) (x : H) (hx : x ∈ LinearMap.range (L.obs A)) :
    ‖x - L.obs B x‖ ≤ δ * ‖x‖ := by
  have he := L.defect B A x
  rw [Set.inter_eq_self_of_subset_right h, fixed (L.project A) hx] at he
  exact he

variable [FiniteDimensional 𝕜 H]

theorem rank_le (A : Set X) : L.rank A ≤ finrank 𝕜 H := Submodule.finrank_le _

theorem rank_mono (hd : δ < 1) : Monotone L.rank := by
  intro A B h
  apply LinearMap.finrank_le_finrank_of_injective (f := restrictRange (L.obs A) (L.obs B))
  exact inj fun v hv hz => by_contra fun hn => nonzero hd (L.gap h v hv) hn hz

theorem norm_sub_le (hd : δ < 1) {A B : Set X} (h : A ⊆ B) (e : L.rank A = L.rank B)
    (x : H) : ‖L.obs A x - L.obs B x‖ ≤ δ * ‖x‖ :=
  close (L.project A) (L.project B) L.nonneg hd (L.gap h) e x

/-- The angle estimate forces injectivity on any sub-event of the larger event. -/
theorem no_loss (hd : δ < 1 / 2) {A B D : Set X} (h : A ⊆ B) (e : L.rank A = L.rank B)
    (i : D ⊆ B) : L.rank (A ∩ D) = L.rank D := by
  have hd' : δ < 1 := by linarith
  apply le_antisymm (L.rank_mono hd' Set.inter_subset_right)
  apply LinearMap.finrank_le_finrank_of_injective
    (f := restrictRange (L.obs D) (L.obs (A ∩ D)))
  apply inj
  intro v hv hz
  by_contra hv0
  obtain ⟨u, hu, he⟩ := lift hd' (L.gap h) e (LinearMap.mem_range_self (L.obs B) v)
  have hu0 : u ≠ 0 := by
    intro hu0
    rw [hu0, map_zero] at he
    exact nonzero hd' (L.gap i v hv) hv0 he.symm
  have small : ‖L.obs A v‖ ≤ δ * ‖v‖ := by
    have d := L.defect A D v
    rw [hz, zero_sub, norm_neg, fixed (L.project D) hv] at d
    exact d
  have hd2 : δ ^ 2 < (1/2 : ℝ) ^ 2 := by
    exact pow_lt_pow_left₀ hd L.nonneg (by decide)
  have lo := overlap (L.project B) (show δ ^ 2 ≤ 1 by linarith) he (L.gap h u hu) (L.gap i v hv)
  have up := (re_inner_le_norm (𝕜 := 𝕜) u (L.obs A v)).trans
    (mul_le_mul_of_nonneg_left small (norm_nonneg _))
  rw [fixed_inner (L.project A) hu] at up
  have margin : δ < 1 - 2 * δ ^ 2 := by linarith
  linarith only [lo, up, mul_lt_mul_of_pos_right margin
    (mul_pos (norm_pos_iff.mpr hu0) (norm_pos_iff.mpr hv0))]

/-- Exact rank stability under arbitrary future intersection. -/
theorem stable (hd : δ < 1 / 2) {A B : Set X} (h : A ⊆ B) (e : L.rank A = L.rank B)
    (C : Set X) : L.rank (C ∩ A) = L.rank (C ∩ B) := by
  have he := L.no_loss hd h e (show C ∩ B ⊆ B from Set.inter_subset_right)
  rw [Set.inter_left_comm, Set.inter_eq_self_of_subset_left h] at he
  exact he

def toRankModel (hd : δ < 1 / 2) : RankModel X where
  rank := L.rank
  mono := L.rank_mono (by linarith)
  stable := L.stable hd

/-- A *single* co-small superset works in every context, independently
of the number of discarded constraints and the dimension of the ambient space. -/
theorem compress [Fintype X] (hd : δ < 1 / 2) (A : Set X) :
    ∃ t : Finset X, A ⊆ (↑t)ᶜ ∧ t.card + L.rank A ≤ L.rank Set.univ ∧
      ∀ C, L.rank (C ∩ A) = L.rank (C ∩ (↑t)ᶜ) ∧
        ∀ x : H, ‖L.obs (C ∩ A) x - L.obs (C ∩ (↑t)ᶜ) x‖ ≤ δ * ‖x‖ := by
  obtain ⟨t, ht, he, hr⟩ := (L.toRankModel hd).compress A
  refine ⟨t, ht, hr, fun C => ?_⟩
  have eq := L.stable hd ht he.symm C
  exact ⟨eq, L.norm_sub_le (by linarith) (Set.inter_subset_inter_right C ht) eq⟩

end ProjectiveLift

end QGCT
