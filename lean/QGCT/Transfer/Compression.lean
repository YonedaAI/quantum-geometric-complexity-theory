module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.Sets

/-!
# Rank-sensitive compression of multiplicative observations

For a map on subsets preserving intersections as composition, adding a constraint
either leaves the observation unchanged, or costs at least one dimension.
The proof uses neither an inner product nor simultaneous diagonalization.
-/

@[expose] public section

namespace QGCT

open Module

variable {X : Type*} {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-! ## A combinatorial criterion

The rank of a meet is a sufficient statistic for this argument if equality
along a comparable pair persists when adding any further constraint. -/

/-- An integer-valued monotone rank with equality stable under restriction. -/
structure RankModel (X : Type*) where
  rank : Set X → ℕ
  mono : Monotone rank
  stable : ∀ {A B : Set X}, A ⊆ B → rank A = rank B →
    ∀ C, rank (C ∩ A) = rank (C ∩ B)

namespace RankModel

variable (R : RankModel X)

/-- A context can restrict a set by any further intersection before reading rank. -/
def profile (A : Set X) : Set X → ℕ := fun C => R.rank (C ∩ A)

theorem profile_eq_iff {A B : Set X} :
    R.profile A = R.profile B ↔ R.rank (A ∩ B) = R.rank A ∧ R.rank (A ∩ B) = R.rank B := by
  constructor
  · intro h
    constructor
    · simpa [profile] using (congrFun h A).symm
    · simpa [profile, Set.inter_comm B A] using congrFun h B
  · rintro ⟨ha, hb⟩
    exact funext fun C => (R.stable Set.inter_subset_left ha C).symm.trans
      (R.stable Set.inter_subset_right hb C)

theorem profile_meet {A B : Set X} (h : R.profile A = R.profile B) (D : Set X) :
    R.profile (D ∩ A) = R.profile (D ∩ B) := by
  ext C
  simpa [profile, Set.inter_assoc] using congrFun h (C ∩ D)

/-- A subfamily of at most the rank drop preserves the rank under all further restrictions. -/
theorem compress_constraints {ι : Type*} (F : ι → Set X) (s : Finset ι) :
    ∃ t ⊆ s, R.rank (⋂ i ∈ t, F i) = R.rank (⋂ i ∈ s, F i) ∧
      t.card + R.rank (⋂ i ∈ s, F i) ≤ R.rank Set.univ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.refl _, rfl, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨t, ht, he, hr⟩ := ih
    rw [Finset.set_biInter_insert]
    by_cases same : R.rank (F a ∩ ⋂ i ∈ s, F i) = R.rank (⋂ i ∈ s, F i)
    · exact ⟨t, ht.trans (Finset.subset_insert _ _), he.trans same.symm, by rw [same]; exact hr⟩
    · have drop := lt_of_le_of_ne (R.mono Set.inter_subset_right) same
      refine ⟨insert a t, Finset.insert_subset_insert a ht, ?_, ?_⟩
      · rw [Finset.set_biInter_insert]
        exact (R.stable (Set.biInter_subset_biInter_left ht) he.symm (F a)).symm
      · rw [Finset.card_insert_of_notMem (fun hat => ha (ht hat))]
        omega

/-- Deleting at most the rank deficit many points from the full set preserves
the rank of an arbitrary target and every restriction of it. -/
theorem compress [Fintype X] (A : Set X) :
    ∃ t : Finset X, A ⊆ (↑t)ᶜ ∧ R.rank (↑t)ᶜ = R.rank A ∧
      t.card + R.rank A ≤ R.rank Set.univ := by
  classical
  let F : X → Set X := fun x => {x}ᶜ
  have aux (s : Finset X) : (⋂ i ∈ s, F i) = (↑s : Set X)ᶜ := by
    ext x
    simp [F]
  have huniv : ((↑(Aᶜ.toFinset) : Set X)ᶜ) = A := by simp
  obtain ⟨t, ht, he, hr⟩ := R.compress_constraints F Aᶜ.toFinset
  rw [aux, aux, huniv] at he
  rw [aux, huniv] at hr
  exact ⟨t, fun x hx hx' => (Set.mem_toFinset.mp (ht hx')) hx, he, hr⟩

end RankModel

/-- A possibly nonunital, possibly non-self-adjoint representation of intersection. -/
structure MeetLift (X : Type*) (K : Type*) [Field K] (V : Type*)
    [AddCommGroup V] [Module K V] where
  obs : Set X → Module.End K V
  meet (A B : Set X) : obs (A ∩ B) = obs A * obs B

namespace MeetLift

variable (L : MeetLift X K V)

theorem absorb {A B : Set X} (h : A ⊆ B) :
    L.obs A * L.obs B = L.obs A ∧ L.obs B * L.obs A = L.obs A := by
  rw [← L.meet, ← L.meet, Set.inter_eq_self_of_subset_left h, Set.inter_eq_self_of_subset_right h]
  exact ⟨rfl, rfl⟩

theorem idempotent (A : Set X) : L.obs A * L.obs A = L.obs A :=
  (L.absorb (A := A) (Set.Subset.refl _)).1

theorem range_mono {A B : Set X} (h : A ⊆ B) :
    LinearMap.range (L.obs A) ≤ LinearMap.range (L.obs B) := by
  rintro _ ⟨v, rfl⟩
  exact ⟨L.obs A v, DFunLike.congr_fun (L.absorb h).2 v⟩

theorem eq_of_range_eq {A B : Set X} (h : A ⊆ B)
    (hEq : LinearMap.range (L.obs A) = LinearMap.range (L.obs B)) :
    L.obs A = L.obs B := by
  ext v
  have hv : L.obs B v ∈ LinearMap.range (L.obs A) := hEq.symm ▸ LinearMap.mem_range_self _ v
  obtain ⟨u, hu⟩ := hv
  calc
    L.obs A v = L.obs A (L.obs B v) := DFunLike.congr_fun (L.absorb h).1.symm v
    _ = L.obs B v := by rw [← hu]; exact DFunLike.congr_fun (L.idempotent A) u

variable [FiniteDimensional K V]

noncomputable def rank (A : Set X) : ℕ := finrank K (LinearMap.range (L.obs A))

theorem rank_le (A : Set X) : L.rank A ≤ finrank K V :=
  Submodule.finrank_le _

theorem rank_drop {A B : Set X} (h : A ⊆ B) (hne : L.obs A ≠ L.obs B) :
    L.rank A < L.rank B := by
  apply Submodule.finrank_lt_finrank_of_lt
  exact lt_of_le_of_ne (L.range_mono h) (fun he => hne (L.eq_of_range_eq h he))

theorem eq_of_rank_eq {A B : Set X} (h : A ⊆ B) (e : L.rank A = L.rank B) :
    L.obs A = L.obs B := by
  by_contra hne
  exact (L.rank_drop h hne).ne e

noncomputable def toRankModel : RankModel X where
  rank := L.rank
  mono := fun _ _ h => Submodule.finrank_mono (L.range_mono h)
  stable := by
    intro A B h e C
    change L.rank A = L.rank B at e
    unfold rank
    rw [L.meet, L.meet, L.eq_of_rank_eq h e]

theorem compress_constraints {ι : Type*} (F : ι → Set X) (s : Finset ι) :
    ∃ t ⊆ s, L.obs (⋂ i ∈ t, F i) = L.obs (⋂ i ∈ s, F i) ∧
      t.card + L.rank (⋂ i ∈ s, F i) ≤ L.rank Set.univ := by
  obtain ⟨t, ht, he, hr⟩ := L.toRankModel.compress_constraints F s
  exact ⟨t, ht, (L.eq_of_rank_eq (Set.biInter_subset_biInter_left ht) he.symm).symm, hr⟩

/-- One can enlarge any Boolean truth set, preserving the full operator, by
excluding no more inputs than the number of lost dimensions. -/
theorem compress [Fintype X] (A : Set X) :
    ∃ t : Finset X, (∀ x ∈ t, x ∉ A) ∧ L.obs (↑t)ᶜ = L.obs A ∧
      t.card + L.rank A ≤ L.rank Set.univ := by
  obtain ⟨t, ht, he, hr⟩ := L.toRankModel.compress A
  exact ⟨t, fun x hx h => ht h hx, (L.eq_of_rank_eq ht he.symm).symm, hr⟩

end MeetLift
end QGCT
