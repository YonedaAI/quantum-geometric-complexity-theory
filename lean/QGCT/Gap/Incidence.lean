module

public import QGCT.Gap.Positive

/-!
# Incidence facts for the seven-variable function

Its accepted weight-two rows form a bipartite graph. The three selector
vertices form its only cover of size at most three. Distinct vertices
have different open neighborhoods.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap

open scoped Classical
open Finset

def Edge (i j : Vertex) := seven (pair i j) = true

def Dominates (i j : Vertex) := ∀ k, Edge i k → Edge j k

def selectors : Finset Vertex := {3,4,5}

instance (i j : Vertex) : Decidable (Edge i j) := by unfold Edge; infer_instance
instance (i j : Vertex) : Decidable (Dominates i j) := by unfold Dominates; infer_instance

theorem no_twins : ∀ i j, Dominates i j → Dominates j i → i = j := by decide

theorem other_neighbor : ∀ i j, Edge i j → ∃ k, Edge i k ∧ ¬ Dominates j k := by decide

theorem escaping_neighbor : ∀ i j, ∃ k, Edge j k ∧ ¬ Dominates i k := by decide

theorem degree_three :
    Edge 1 3 ∧ Edge 2 3 ∧ Edge 6 3 ∧ ¬ Dominates 4 3 ∧ ¬ Dominates 5 3 := by decide

theorem cover_small (M : Finset Vertex) (hs : M.card ≤ 3)
    (h : ∀ i ∉ M, ∀ j, Edge i j → j ∈ M) : M = selectors := by
  have step (i j a b c d : Vertex) (hi : i ∉ M)
      (ha : Edge i a) (hb : Edge i b) (hc : Edge i c) (hd : Edge j d)
      (ht : ({a,b,c} : Finset Vertex).card = 3)
      (hj : j ∉ ({a,b,c} : Finset Vertex)) (he : d ∉ ({a,b,c} : Finset Vertex)) :
      False := by
    have hu : ({a,b,c} : Finset Vertex) ⊆ M := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨h i hi _ ha,h i hi _ hb,h i hi _ hc⟩
    have hm := eq_of_subset_of_card_le hu (ht ▸ hs)
    rw [hm] at hj he
    exact he (h j hj d hd)
  have h₃ : (3 : Vertex) ∈ M := by
    by_contra hn
    exact step 3 4 1 2 6 0 hn (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have h₄ : (4 : Vertex) ∈ M := by
    by_contra hn
    exact step 4 5 0 2 6 1 hn (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have h₅ : (5 : Vertex) ∈ M := by
    by_contra hn
    exact step 5 3 0 1 6 2 hn (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  exact (eq_of_subset_of_card_le (show selectors ⊆ M by simp [selectors,insert_subset_iff,h₃,h₄,h₅])
    (hs.trans (by decide))).symm

end QGCT.Gap
