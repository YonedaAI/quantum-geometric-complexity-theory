module

public import QGCT.Quantum.ArcTransport

/-!
# A quadratic indexing restriction for every balanced arc partition

Alice stores a bit on each selected arc of her side. To request one bit
Bob changes a single edge of his base cycle, so he needs to control just
two coordinates for that request. Every other coordinate where the two
parties agree on a fixed value can be allocated arbitrarily.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib
open Cslib.ForMathlib.Equiv.Perm (matrixBits matrixBits_finProdFinEquiv)
open QGCT.BooleanSemantics

namespace QGCT.Quantum.ArcCut

variable {m : ℕ} {D : Finset (Fin (m * m))}
  {S : Finset (Fin m)} {σ : Perm (Fin m)} {L : Finset (↥S × ↥(Sᶜ))}

/-- Ownership required at the three arcs of each position in L. -/
def Controls (D : Finset (Fin (m * m))) (σ : Perm (Fin m))
    (L : Finset (↥S × ↥(Sᶜ))) : Prop :=
  ∀ u ∈ L, finProdFinEquiv (u.1.val, σ u.2.val) ∈ D ∧
    finProdFinEquiv (u.2.val, σ u.1.val) ∉ D ∧ finProdFinEquiv (u.2.val, σ u.2.val) ∉ D

private def fill (d : ↥L → Bool) (u : ↥S × ↥(Sᶜ)) : Bool :=
  if h : u ∈ L then d ⟨u, h⟩ else false

private lemma unchanged_table (h : Controls D σ L) (d : ↥L → Bool) {i v : Fin m}
    (hi : i ∈ S) (hv : finProdFinEquiv (i, v) ∉ D) :
    tableGraph S σ (fill d) (finProdFinEquiv (i, v)) = matrixBits σ (finProdFinEquiv (i, v)) := by
  obtain ⟨k, rfl⟩ := σ.surjective v
  simp only [matrixBits_finProdFinEquiv, tableGraph, Equiv.symm_apply_apply, hi, ↓reduceDIte,
    Equiv.apply_eq_iff_eq]
  by_cases hk : k ∈ Sᶜ
  · have hne : i ≠ k := fun he => mem_compl.mp hk (he ▸ hi)
    have hL : (⟨i, hi⟩, ⟨k, hk⟩) ∉ L := fun hu => hv (h _ hu).1
    simp [hk, fill, hL, hne]
  · simp [hk]

private lemma unchanged_query (h : Controls D σ L) (u : ↥L) {i v : Fin m}
    (hi : i ∉ S) (hv : finProdFinEquiv (i, v) ∈ D) :
    matrixBits σ (finProdFinEquiv (i, v)) =
      matrixBits (σ * swap u.val.1.val u.val.2.val) (finProdFinEquiv (i, v)) := by
  rw [matrixBits_finProdFinEquiv, matrixBits_finProdFinEquiv, Perm.mul_apply]
  by_cases he : i = u.val.2.val
  · subst i
    have h₁ : σ u.val.1.val ≠ v := fun e => (h _ u.property).2.1 (e.symm ▸ hv)
    have h₂ : σ u.val.2.val ≠ v := fun e => (h _ u.property).2.2 (e.symm ▸ hv)
    simp [h₁, h₂]
  · have hne : i ≠ u.val.1.val := fun e => hi (e.symm ▸ u.val.1.property)
    rw [swap_apply_of_ne_of_ne hne he]

private lemma reconstruct (h : Controls D σ L) (d : ↥L → Bool) (u : ↥L) :
    mix D (mix (rowSplit S) (tableGraph S σ (fill d)) (matrixBits σ))
      (mix (rowSplit S) (matrixBits σ) (matrixBits (σ * swap u.val.1.val u.val.2.val))) =
    mix (rowSplit S) (tableGraph S σ (fill d)) (matrixBits (σ * swap u.val.1.val u.val.2.val)) := by
  funext k
  obtain ⟨⟨i, v⟩, rfl⟩ := finProdFinEquiv.surjective k
  simp only [mix, rowSplit, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
  by_cases hi : i ∈ S <;> by_cases hv : finProdFinEquiv (i, v) ∈ D <;>
    simp only [hi, hv, ↓reduceIte]
  · exact (unchanged_table h d hi hv).symm
  · exact unchanged_query h u hi hv

theorem Controls.embeds (h : Controls D σ L)
    (hσ : ∀ i ∈ S, ∀ j ∈ Sᶜ, (σ * swap i j).IsCycleOn Set.univ) : Embeds D ↥L := by
  refine ⟨fun d => mix (rowSplit S) (tableGraph S σ (fill d)) (matrixBits σ),
    fun u => mix (rowSplit S) (matrixBits σ) (matrixBits (σ * swap u.val.1.val u.val.2.val)),
    fun d u => ?_⟩
  rw [reconstruct h d u, directedHamiltonian_index _ _ _
    (hσ _ u.val.1.property _ u.val.2.property)]
  exact dite_eq_left u.property

theorem embeds_of_patterns (hD : m ^ 4 ≤ 320 * (patterns D).card) (hm : 32 ≤ m) :
    ∃ k, m ^ 2 ≤ 1600 * k ∧ Embeds D (Fin k) := by
  obtain ⟨S, σ, τ, L, hσ, hL, hp⟩ := many_positions hD hm
  have h : Controls (pullCut (τ.prodCongr τ) D) σ L := by
    intro u hu
    have ht := (mem_patterns.mp (hp u hu)).2
    simp only [mem_pullCut]
    exact ht
  refine ⟨L.card, hL, ?_⟩
  exact ((h.embeds hσ).relabel).reindex (Fintype.equivFinOfCardEq (Fintype.card_coe L))

/-- Every balanced partition of nondiagonal arcs contains a random access
problem on at least m²/1600 independently specified bits. -/
theorem balanced_index (hD : Balanced D) (hm : 32 ≤ m) :
    ∃ k, m ^ 2 ≤ 1600 * k ∧ Embeds D (Fin k) := by
  rcases balanced_patterns hD hm with h | h
  · exact embeds_of_patterns h hm
  · obtain ⟨k, hk, he⟩ := embeds_of_patterns h hm
    exact ⟨k, hk, he.reverse⟩

end QGCT.Quantum.ArcCut
