module

public import QGCT.Transfer.Compression

/-!
# Joint spectral multiplicities without a splitting field

A meet representation is built out of Boolean characters. We split it by
each coatom and count rank directly over the ground field, allowing
positive characteristic and nonunital representations.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Module Finset

namespace QGCT.MeetLift

variable {X : Type*} {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (L : MeetLift X K V)

def keep (D : Set X) : MeetLift X K V where
  obs A := L.obs (A ∩ D)
  meet A B := by
    rw [← L.meet]
    congr 1
    ext x
    simp only [Set.mem_inter_iff]
    tauto

def drop (D : Set X) : MeetLift X K V where
  obs A := L.obs A - L.obs (A ∩ D)
  meet A B := by
    rw [sub_mul, mul_sub, mul_sub, ← L.meet, ← L.meet, ← L.meet, ← L.meet]
    have e : A ∩ D ∩ B = A ∩ D ∩ (B ∩ D) := by
      ext x
      simp only [Set.mem_inter_iff]
      tauto
    rw [e, sub_self, sub_zero, Set.inter_assoc]

theorem ran_split (D A : Set X) :
    LinearMap.range ((L.keep D).obs A) ⊔ LinearMap.range ((L.drop D).obs A) =
      LinearMap.range (L.obs A) := by
  apply le_antisymm
  · refine sup_le (L.range_mono Set.inter_subset_left) ?_
    rintro _ ⟨x, rfl⟩
    exact Submodule.sub_mem _ (LinearMap.mem_range_self _ _)
      (L.range_mono Set.inter_subset_left (LinearMap.mem_range_self _ _))
  · rintro _ ⟨x, rfl⟩
    refine Submodule.mem_sup.mpr ⟨_, LinearMap.mem_range_self _ x, _,
      LinearMap.mem_range_self _ x, ?_⟩
    exact add_sub_cancel _ _

theorem ran_disjoint (D A : Set X) :
    LinearMap.range ((L.keep D).obs A) ⊓ LinearMap.range ((L.drop D).obs A) = ⊥ := by
  rw [eq_bot_iff]
  intro y h
  obtain ⟨x, hx⟩ := h.1
  obtain ⟨z, hz⟩ := h.2
  have hh : L.obs (A ∩ D) * (L.obs A - L.obs (A ∩ D)) = 0 := by
    rw [mul_sub, (L.absorb (A := A ∩ D) (B := A) Set.inter_subset_left).1,
      L.idempotent, sub_self]
  have hf : L.obs (A ∩ D) y = y := by
    rw [← hx]
    exact DFunLike.congr_fun (L.idempotent _) x
  rw [Submodule.mem_bot, ← hf, ← hz]
  exact DFunLike.congr_fun hh z

variable [FiniteDimensional K V]

theorem rank_split (D A : Set X) :
    L.rank A = (L.keep D).rank A + (L.drop D).rank A := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range ((L.keep D).obs A)) (LinearMap.range ((L.drop D).obs A))
  rw [ran_split, ran_disjoint, finrank_bot, add_zero] at h
  exact h

def represented (s : Finset X) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℕ) (A : Ω → Set X),
    ∀ t : Set X, t ⊆ (↑s : Set X) →
       L.rank tᶜ = ∑ i, if t ⊆ A i then w i else 0

theorem decompose_aux (s : Finset X) : L.represented s := by
  induction s using Finset.induction_on generalizing L with
  | empty =>
    refine ⟨Unit, inferInstance, fun _ => L.rank Set.univ, fun _ => Set.univ, ?_⟩
    intro t ht
    have ht' : t = ∅ := by simpa using ht
    simp [ht']
  | @insert x s _ ih =>
    let D : Set X := {x}ᶜ
    obtain ⟨I, wi, a, A, ha⟩ := ih (L.keep D)
    obtain ⟨J, wj, b, B, hb⟩ := ih (L.drop D)
    refine ⟨I ⊕ J, inferInstance, Sum.elim a b,
      Sum.elim (fun i => insert x (A i)) (fun j => B j \ {x}), ?_⟩
    intro t ht
    let u : Set X := t \ {x}
    have hu : u ⊆ (↑s : Set X) := by
      intro y hy
      exact (mem_insert.mp (ht hy.1)).resolve_left hy.2
    have hd : tᶜ ∩ D = uᶜ ∩ D := by ext; simp [D, u]; tauto
    have hk : (L.keep D).rank tᶜ = (L.keep D).rank uᶜ := by
      exact congrArg L.rank hd
    rw [L.rank_split D, hk, ha u hu, Fintype.sum_sum_type]
    congr 1
    · apply sum_congr rfl
      intro i _
      have he : u ⊆ A i ↔ t ⊆ insert x (A i) := by
        simp only [u, Set.subset_def, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
        grind
      by_cases hh : u ⊆ A i <;> simp [hh, show (t ⊆ insert x (A i)) = (u ⊆ A i) from propext he.symm]
    · by_cases hx : x ∈ t
      · have he (j : J) : ¬ t ⊆ B j \ {x} := fun h => (h hx).2 rfl
        have hd' : tᶜ ∩ D = tᶜ := Set.inter_eq_self_of_subset_left
          (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx))
        have hz : (L.drop D).obs tᶜ = 0 := by
          change L.obs tᶜ - L.obs (tᶜ ∩ D) = 0
          rw [hd', sub_self]
        simp [rank, hz, he]
      have ht' : u = t := by ext; simp [u]; grind
      rw [← ht', hb _ hu]
      apply sum_congr rfl
      intro j _
      have he : u ⊆ B j ↔ u ⊆ B j \ {x} :=
        ⟨fun h y hy => ⟨h hy, hy.2⟩, fun h y hy => (h hy).1⟩
      by_cases hh : u ⊆ B j <;> simp [hh, propext he.symm]

theorem decompose [Finite X] :
    ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℕ) (A : Ω → Set X),
      ∀ t : Set X, L.rank tᶜ = ∑ i, if t ⊆ A i then w i else 0 := by
  let := Fintype.ofFinite X
  obtain ⟨Ω, hΩ, w, A, h⟩ := L.decompose_aux univ
  exact ⟨Ω, hΩ, w, A, fun t => h t (by simp)⟩

end QGCT.MeetLift
