module

public import QGCT.LinearRank.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Ingleton for finite-dimensional subspaces

The ambient vector space can have any dimension, and the scalars can
be any division ring. The intersection of two subspaces provides their
common information. This proves the Ingleton axiom for the dimension
of a finite sum of individually finite-dimensional subspaces.
-/

@[expose] public section

noncomputable section

namespace QGCT.LinearRank.Subspaces

open Module

variable {K V α : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

def dim (A : Submodule K V) : ℝ := finrank K A

theorem dim_mono {A B : Submodule K V} [FiniteDimensional K B] (h : A ≤ B) :
    dim A ≤ dim B := by
  unfold dim
  exact_mod_cast Submodule.finrank_mono h

theorem modular (A B : Submodule K V) [FiniteDimensional K A] [FiniteDimensional K B] :
    dim (A ⊔ B) + dim (A ⊓ B) = dim A + dim B := by
  unfold dim
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq A B

/-- The common subspace, given a third subspace, contributes at most
the conditional mutual information. -/
theorem common_conditional (A B C : Submodule K V)
    [FiniteDimensional K A] [FiniteDimensional K B] [FiniteDimensional K C] :
    dim ((A ⊓ B) ⊔ C) + dim ((A ⊔ B) ⊔ C) ≤ dim (A ⊔ C) + dim (B ⊔ C) := by
  have hm := dim_mono (show (A ⊓ B) ⊔ C ≤ (A ⊔ C) ⊓ (B ⊔ C) from
    le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _))
  have he := modular (A ⊔ C) (B ⊔ C)
  rw [show (A ⊔ C) ⊔ (B ⊔ C) = (A ⊔ B) ⊔ C by
    rw [sup_sup_sup_comm, sup_idem]] at he
  linarith

theorem common_bound (M C D : Submodule K V)
    [FiniteDimensional K M] [FiniteDimensional K C] [FiniteDimensional K D] :
    dim M + dim (C ⊔ D) ≤ dim (M ⊔ C) + dim (M ⊔ D) := by
  have h₁ := dim_mono (show M ≤ (M ⊔ C) ⊓ (M ⊔ D) from le_inf le_sup_left le_sup_left)
  have h₂ := dim_mono (show C ⊔ D ≤ (M ⊔ C) ⊔ (M ⊔ D) from sup_le_sup le_sup_right le_sup_right)
  linarith [modular (M ⊔ C) (M ⊔ D)]

theorem ingleton (A B C D : Submodule K V)
    [FiniteDimensional K A] [FiniteDimensional K B]
    [FiniteDimensional K C] [FiniteDimensional K D] :
    dim A + dim B + dim (C ⊔ D) + dim ((A ⊔ B) ⊔ C) + dim ((A ⊔ B) ⊔ D) ≤
      dim (A ⊔ B) + dim (A ⊔ C) + dim (A ⊔ D) + dim (B ⊔ C) + dim (B ⊔ D) := by
  linarith [modular A B, common_conditional A B C, common_conditional A B D,
    common_bound (A ⊓ B) C D]

variable (U : α → Submodule K V)

def total (S : Set α) : Submodule K V := ⨆ f ∈ S, U f

theorem total_mono : Monotone (total U) := fun _ _ h => iSup_le_iSup_of_subset h

@[simp] theorem total_union (A B : Set α) :
    total U (A ∪ B) = total U A ⊔ total U B := by
  simp only [total, Set.mem_union, iSup_or, iSup_sup_eq]

@[simp] theorem total_empty : total U ∅ = ⊥ := by
  simp [total]

@[simp] theorem total_singleton (f : α) : total U {f} = U f := by
  simp [total]

@[simp] theorem total_insert (f : α) (S : Set α) :
    total U (insert f S) = U f ⊔ total U S := by
  rw [← Set.singleton_union, total_union, total_singleton]

variable [Finite α] [∀ x, FiniteDimensional K (U x)]

instance total_finite (S : Set α) : FiniteDimensional K (total U S) := by
  unfold total
  infer_instance

/-- The pool rank given by a finite sum of subspaces. -/
def rank : Rank α where
  value S := dim (total U S)
  empty := by rw [total_empty]; simp [dim]
  mono _ _ h := dim_mono (total_mono U h)
  square A B := by
    rw [total_union]
    have hm := dim_mono (show total U (A ∩ B) ≤ total U A ⊓ total U B from
      le_inf (total_mono U Set.inter_subset_left) (total_mono U Set.inter_subset_right))
    linarith [modular (total U A) (total U B)]

@[simp] theorem rank_value (S : Set α) : (rank U).value S = dim (total U S) := rfl

theorem rank_ingleton : (rank U).Ingleton := by
  intro A B C D
  simp only [Rank.info, Rank.cmi, Rank.gain, rank_value, total_union]
  linarith [ingleton (total U A) (total U B) (total U C) (total U D)]

end QGCT.LinearRank.Subspaces
