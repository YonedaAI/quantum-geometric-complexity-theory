module

public import QGCT.Quantum.ArcAveraging
public import QGCT.Quantum.TokenMatrix
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Opposite colors on pairs of disjoint arcs

Each minority arc has at least the majority count minus 4m choices of
a disjoint partner. Either orientation works. Averaging over a common
vertex permutation transfers this density to the control pairs in the
cell construction.
-/

@[expose] public section

noncomputable section

open Finset Equiv QGCT.BooleanSemantics QGCT.Quantum.ArcCut

namespace QGCT.Quantum.Token

variable {m : ℕ} {D : Finset (Fin (m*m))}

def small (D : Finset (Fin (m*m))) :=
  min (activeArcs D).card (activeArcs Dᶜ).card

def ordered (D : Finset (Fin (m*m))) : Finset (Quad m) :=
  (activeArcs D ×ˢ activeArcs Dᶜ).filter fun z => separate z.1 z.2

def opposite (D : Finset (Fin (m*m))) := ordered D ∪ ordered Dᶜ

lemma mem_opposite {z : Quad m} :
    z ∈ opposite D ↔ distinct z ∧
      ¬(finProdFinEquiv z.1 ∈ D ↔ finProdFinEquiv z.2 ∈ D) := by
  simp only [opposite,mem_union,ordered,mem_filter,mem_product,mem_activeArcs,
    mem_compl,compl_compl,distinct]
  tauto

private lemma disjoint_choices (D : Finset (Fin (m * m))) (b : QGCT.BooleanSemantics.Arc m) :
    (activeArcs D).card - 4 * m ≤ ((activeArcs D).filter (fun a => separate a b)).card := by
  let ends : Finset (Fin m) := {b.1, b.2}
  let bad : Finset (QGCT.BooleanSemantics.Arc m) := (ends ×ˢ univ) ∪ (univ ×ˢ ends)
  have hends : ends.card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  have hbad : bad.card ≤ 4 * m := by
    apply (card_union_le _ _).trans
    rw [card_product, card_product, card_univ, Fintype.card_fin, mul_comm m]
    have := Nat.mul_le_mul_right m hends
    omega
  apply le_trans (Nat.sub_le_sub_left hbad _)
  apply (le_card_sdiff bad (activeArcs D)).trans
  apply card_le_card
  intro a ha
  have h := (mem_sdiff.mp ha).2
  simp only [bad, ends, mem_union, mem_product, mem_insert, mem_singleton, mem_univ,
    and_true, true_and] at h
  exact mem_filter.mpr ⟨(mem_sdiff.mp ha).1, by unfold separate; tauto⟩

lemma ordered_count (D : Finset (Fin (m*m))) :
    (activeArcs Dᶜ).card * ((activeArcs D).card - 4*m) ≤ (ordered D).card := by
  have h := sum_le_sum (s := activeArcs Dᶜ) (fun b _ => disjoint_choices D b)
  rw [sum_const,smul_eq_mul] at h
  simp only [ordered,card_filter,sum_product]
  rw [sum_comm]
  simpa only [card_filter] using h

lemma ordered_symm (D : Finset (Fin (m*m))) : (ordered D).card ≤ (ordered Dᶜ).card := by
  apply card_le_card_of_injOn Prod.swap _ (Equiv.prodComm _ _).injective.injOn
  intro z hz
  obtain ⟨h,h'⟩ := mem_filter.mp hz
  rw [ordered,compl_compl]
  obtain ⟨h₁,h₂⟩ := mem_product.mp h
  exact mem_filter.mpr ⟨mem_product.mpr ⟨h₂,h₁⟩,
    h'.1.symm,h'.2.2.1.symm,h'.2.1.symm,h'.2.2.2.symm⟩

theorem opposite_count (D : Finset (Fin (m*m))) :
    (m*m-9*m)*small D ≤ (opposite D).card := by
  have hd : Disjoint (ordered D) (ordered Dᶜ) := by
    apply disjoint_left.mpr
    intro z hz hz'
    have h₁ := (mem_activeArcs.mp (mem_product.mp (mem_filter.mp hz).1).1).2
    have h₂ := (mem_activeArcs.mp (mem_product.mp (mem_filter.mp hz').1).1).2
    exact mem_compl.mp h₂ h₁
  rw [opposite,card_union_of_disjoint hd]
  have he := active_sum D
  have hm : m*(m-1)+m = m*m := by
    rw [Nat.mul_sub,Nat.mul_one,Nat.sub_add_cancel (Nat.le_mul_self m)]
  unfold small
  rcases le_total (activeArcs Dᶜ).card (activeArcs D).card with h | h
  · rw [min_eq_right h]
    have hu : m*m-9*m ≤ 2*((activeArcs D).card-4*m) := by omega
    linarith only [Nat.mul_le_mul_right (activeArcs Dᶜ).card hu,ordered_count D,ordered_symm D]
  rw [min_eq_left h]
  have hu : m*m-9*m ≤ 2*((activeArcs Dᶜ).card-4*m) := by omega
  have hx := ordered_count Dᶜ
  have hy := ordered_symm Dᶜ
  rw [compl_compl] at hx hy
  linarith only [Nat.mul_le_mul_right (activeArcs D).card hu,hx,hy]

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
  univ.filter fun τ => mapQuad τ z ∈ opposite D

private lemma hits_le {z : Quad m} (hz : distinct z) (w : Quad m) :
    (hits D w).card ≤ (hits D z).card := by
  by_cases hw : distinct w
  · obtain ⟨τ, hτ⟩ := mapQuad_transitive hz hw
    apply card_le_card_of_injOn (fun ρ => ρ * τ) _ (Equiv.mulRight τ).injective.injOn
    intro ρ hρ
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    change mapQuad ρ (mapQuad τ z) ∈ opposite D
    rw [hτ]
    exact (mem_filter.mp hρ).2
  · have he : hits D w = ∅ := by
      apply eq_empty_of_forall_notMem
      intro ρ hρ
      have h := (mem_opposite.mp (mem_filter.mp hρ).2).1
      exact hw (by simpa [distinct, separate, mapQuad] using h)
    simp [he]

private lemma sum_hits (D : Finset (Fin (m * m))) :
    (∑ z, (hits D z).card) = Fintype.card (Perm (Fin m)) * (opposite D).card := by
  simp only [hits, card_filter]
  rw [sum_comm]
  have he (τ : Perm (Fin m)) :
      (∑ z : Quad m, if mapQuad τ z ∈ opposite D then 1 else 0) = (opposite D).card := by
    rw [Equiv.sum_comp (mapQuad τ) (fun z => if z ∈ opposite D then 1 else 0)]
    simp
  simp only [he, sum_const, card_univ, smul_eq_mul]

theorem opposite_frequency (D : Finset (Fin (m * m))) {z : Quad m} (hz : distinct z) :
    Fintype.card (Perm (Fin m)) * (opposite D).card ≤
      m ^ 4 * (univ.filter fun τ : Perm (Fin m) => mapQuad τ z ∈ opposite D).card := by
  rw [← sum_hits D]
  have h := sum_le_card_nsmul univ (fun w => (hits D w).card) (hits D z).card
    (fun w _ => hits_le hz w)
  have hm : Fintype.card (Quad m) = m ^ 4 := by
    simp only [Quad, Fintype.card_prod, Fintype.card_fin]
    ring
  simpa only [card_univ, hm, smul_eq_mul, hits] using h

/-- A common permutation places at least the expected number of positions
in the prescribed pattern. There is no independence assumption on positions. -/
theorem exists_relabel {J : Type*} [Fintype J] (D : Finset (Fin (m * m)))
    (z : J → Quad m) (hz : ∀ j, distinct (z j)) :
    ∃ τ : Perm (Fin m), Fintype.card J * (opposite D).card ≤
      m ^ 4 * (univ.filter fun j => mapQuad τ (z j) ∈ opposite D).card := by
  have h :
      (∑ _ : Perm (Fin m), Fintype.card J * (opposite D).card) ≤
      ∑ τ : Perm (Fin m), m ^ 4 * (univ.filter fun j => mapQuad τ (z j) ∈ opposite D).card := by
    have he := sum_le_sum (s := univ) (fun j _ => opposite_frequency D (hz j))
    simp only [← mul_sum, card_filter] at he ⊢
    rw [sum_comm (γ := J)] at he
    simp only [sum_const, card_univ, smul_eq_mul] at he ⊢
    simpa only [mul_left_comm (Fintype.card J)] using he
  obtain ⟨τ, _, hτ⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨τ, hτ⟩

end QGCT.Quantum.Token
