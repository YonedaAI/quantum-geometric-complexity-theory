module

public import QGCT.Quantum.ArcPatterns
public import QGCT.Quantum.CommunicationIndex
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Simultaneous occurrence of many bit positions

Permutations act transitively on the ordered quadruples of distinct
vertices. Averaging over a common relabeling of two base cycles places
many of their potential bit positions in the desired arc pattern at once.
-/

@[expose] public section

noncomputable section

open Finset Equiv
open QGCT.BooleanSemantics

namespace QGCT.Quantum.ArcCut

variable {m : ℕ} {D : Finset (Fin (m * m))}

def mapQuad (τ : Perm (Fin m)) : Perm (Quad m) :=
  (τ.prodCongr τ).prodCongr (τ.prodCongr τ)

private def coordinates (z : Quad m) : Fin 4 → Fin m := ![z.1.1, z.1.2, z.2.1, z.2.2]

private lemma coordinates_injective {z : Quad m} (h : distinct z) :
    Function.Injective (coordinates z) := by
  rcases z with ⟨⟨i, q⟩, ⟨j, p⟩⟩
  obtain ⟨hiq, hjp, hij, hip, hqj, hqp⟩ := h
  intro a b
  fin_cases a <;> fin_cases b <;> simp_all [coordinates, ne_comm]

private lemma mapQuad_transitive {z w : Quad m} (hz : distinct z) (hw : distinct w) :
    ∃ τ : Perm (Fin m), mapQuad τ z = w := by
  classical
  let e := Equiv.ofInjective _ (coordinates_injective hz)
  let f := Equiv.ofInjective _ (coordinates_injective hw)
  let g := e.symm.trans f
  have he (i : Fin 4) : g.extendSubtype (coordinates z i) = coordinates w i := by
    rw [g.extendSubtype_apply_of_mem _ (Set.mem_range_self i)]
    change (f (e.symm (e i))).val = coordinates w i
    rw [Equiv.symm_apply_apply]
    rfl
  exact ⟨g.extendSubtype, Prod.ext (Prod.ext (he 0) (he 1)) (Prod.ext (he 2) (he 3))⟩

private def hits (D : Finset (Fin (m * m))) (z : Quad m) : Finset (Perm (Fin m)) :=
  univ.filter fun τ => mapQuad τ z ∈ patterns D

private lemma hits_le {z : Quad m} (hz : distinct z) (w : Quad m) :
    (hits D w).card ≤ (hits D z).card := by
  by_cases hw : distinct w
  · obtain ⟨τ, hτ⟩ := mapQuad_transitive hz hw
    apply card_le_card_of_injOn (fun ρ => ρ * τ) _ (Equiv.mulRight τ).injective.injOn
    intro ρ hρ
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    change mapQuad ρ (mapQuad τ z) ∈ patterns D
    rw [hτ]
    exact (mem_filter.mp hρ).2
  · have he : hits D w = ∅ := by
      apply eq_empty_of_forall_notMem
      intro ρ hρ
      have h := distinct_of_mem (mem_filter.mp hρ).2
      exact hw (by simpa [distinct, separate, mapQuad] using h)
    simp [he]

private lemma sum_hits (D : Finset (Fin (m * m))) :
    (∑ z, (hits D z).card) = Fintype.card (Perm (Fin m)) * (patterns D).card := by
  simp only [hits, card_filter]
  rw [sum_comm]
  have he (τ : Perm (Fin m)) :
      (∑ z : Quad m, if mapQuad τ z ∈ patterns D then 1 else 0) = (patterns D).card := by
    rw [Equiv.sum_comp (mapQuad τ) (fun z => if z ∈ patterns D then 1 else 0)]
    simp
  simp only [he, sum_const, card_univ, smul_eq_mul]

theorem pattern_frequency (D : Finset (Fin (m * m))) {z : Quad m} (hz : distinct z) :
    Fintype.card (Perm (Fin m)) * (patterns D).card ≤
      m ^ 4 * (univ.filter fun τ : Perm (Fin m) => mapQuad τ z ∈ patterns D).card := by
  rw [← sum_hits D]
  have h := sum_le_card_nsmul univ (fun w => (hits D w).card) (hits D z).card
    (fun w _ => hits_le hz w)
  have hm : Fintype.card (Quad m) = m ^ 4 := by
    simp only [Quad, Arc, Fintype.card_prod, Fintype.card_fin]
    ring
  simpa only [card_univ, hm, smul_eq_mul, hits] using h

/-- A common permutation places at least the expected number of positions
in the prescribed pattern. There is no independence assumption on positions. -/
theorem exists_relabel {J : Type*} [Fintype J] (D : Finset (Fin (m * m)))
    (z : J → Quad m) (hz : ∀ j, distinct (z j)) :
    ∃ τ : Perm (Fin m), Fintype.card J * (patterns D).card ≤
      m ^ 4 * (univ.filter fun j => mapQuad τ (z j) ∈ patterns D).card := by
  have h :
      (∑ _ : Perm (Fin m), Fintype.card J * (patterns D).card) ≤
      ∑ τ : Perm (Fin m), m ^ 4 * (univ.filter fun j => mapQuad τ (z j) ∈ patterns D).card := by
    have he := sum_le_sum (s := univ) (fun j _ => pattern_frequency D (hz j))
    simp only [← mul_sum, card_filter] at he ⊢
    rw [sum_comm (γ := J)] at he
    simp only [sum_const, card_univ, smul_eq_mul] at he ⊢
    simpa only [mul_left_comm (Fintype.card J)] using he
  obtain ⟨τ, _, hτ⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨τ, hτ⟩

/-- For two base cycles, (i,j) stores a bit at i→σ(j). Bob tests it by
removing j→σ(j) and inserting j→σ(i). -/
def position (σ : Perm (Fin m)) (i j : Fin m) : Quad m :=
  ((i, σ j), (j, σ i))

lemma distinct_position {S : Finset (Fin m)} {σ : Perm (Fin m)}
    (h : ∀ i ∈ S, ∀ j ∈ Sᶜ, (σ * swap i j).IsCycleOn Set.univ)
    (hs : 1 < S.card) (ht : 1 < Sᶜ.card) {i j : Fin m} (hi : i ∈ S) (hj : j ∈ Sᶜ) :
    distinct (position σ i j) := by
  have hij : i ≠ j := fun he => mem_compl.mp hj (he ▸ hi)
  have hn : (Set.univ : Set (Fin m)).Nontrivial :=
    ⟨i, Set.mem_univ _, j, Set.mem_univ _, hij⟩
  have h₁ : σ j ≠ i := by simpa using (h i hi j hj).apply_ne hn (Set.mem_univ i)
  have h₂ : σ i ≠ j := by simpa using (h i hi j hj).apply_ne hn (Set.mem_univ j)
  obtain ⟨i', hi', hii⟩ := exists_mem_ne hs i
  obtain ⟨j', hj', hjj⟩ := exists_mem_ne ht j
  have h₃ : σ i ≠ i := by
    have he := (h i' hi' j hj).apply_ne hn (Set.mem_univ i)
    rwa [Perm.mul_apply, swap_apply_of_ne_of_ne hii.symm hij] at he
  have h₄ : σ j ≠ j := by
    have he := (h i hi j' hj').apply_ne hn (Set.mem_univ j)
    rwa [Perm.mul_apply, swap_apply_of_ne_of_ne hij.symm hjj.symm] at he
  exact ⟨h₁.symm, h₂.symm, hij, h₃.symm, h₄, σ.injective.ne hij.symm⟩

/-- At least m² / 1600 simultaneously usable bit positions on a common
pair of cycles when the favorable orientation has been chosen. -/
theorem many_positions (hD : m ^ 4 ≤ 320 * (patterns D).card) (hm : 32 ≤ m) :
    ∃ (S : Finset (Fin m)) (σ τ : Perm (Fin m)) (L : Finset (↥S × ↥(Sᶜ))),
      (∀ i ∈ S, ∀ j ∈ Sᶜ, (σ * swap i j).IsCycleOn Set.univ) ∧
      m ^ 2 ≤ 1600 * L.card ∧
      ∀ u ∈ L, mapQuad τ (position σ u.1.val u.2.val) ∈ patterns D := by
  obtain ⟨S, _, hs⟩ := exists_subset_card_eq
    (show m / 2 ≤ (univ : Finset (Fin m)).card by simp; omega)
  have ht : Sᶜ.card = m - m / 2 := by rw [card_compl, Fintype.card_fin, hs]
  obtain ⟨σ, hσ⟩ := exists_joinable_cycles S
  let z (u : ↥S × ↥(Sᶜ)) := position σ u.1.val u.2.val
  obtain ⟨τ, hτ⟩ := exists_relabel D z (fun u =>
    distinct_position hσ (by omega) (by omega) u.1.property u.2.property)
  let L := univ.filter (fun u => mapQuad τ (z u) ∈ patterns D)
  refine ⟨S, σ, τ, L, hσ, ?_, fun _ hu => (mem_filter.mp hu).2⟩
  have hJ : m ^ 2 ≤ 5 * Fintype.card (↥S × ↥(Sᶜ)) := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
    have h₁ : 2 * m ≤ 5 * S.card := by omega
    have h₂ : m ≤ 2 * Sᶜ.card := by omega
    nlinarith [Nat.mul_le_mul h₁ h₂]
  change Fintype.card (↥S × ↥(Sᶜ)) * (patterns D).card ≤ m ^ 4 * L.card at hτ
  apply le_of_mul_le_mul_left _ (show 0 < m ^ 4 by positivity)
  nlinarith [Nat.mul_le_mul hJ hD]

end QGCT.Quantum.ArcCut
