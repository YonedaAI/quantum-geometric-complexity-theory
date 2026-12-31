module

public import QGCT.Quantum.ScatterExpansion

/-!
# Induced pairs in a directed permutation graph

From a crossing i → π i we delete the two possible conflicts at
distance two. Every remaining pair can now be activated independently.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv

namespace QGCT.Quantum.Scatter

variable {U : Type} [Fintype U] [DecidableEq U] {S T X Y : Finset U}

structure Match (π : Perm U) (D M : Finset U) : Prop where
  split : (∀ i ∈ M, i ∈ D ∧ π i ∉ D) ∨ (∀ i ∈ M, i ∉ D ∧ π i ∈ D)
  clean : ∀ i ∈ M, ∀ j ∈ M, π (π i) = j → i = j

omit [Fintype U] [DecidableEq U] in
lemma thin (π : Perm U) (S : Finset U) :
    ∃ M ⊆ S, S.card ≤ 3*M.card ∧ ∀ i ∈ M, ∀ j ∈ M, π (π i) = j → i = j := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with rfl | ⟨i,hi⟩
    · exact ⟨∅,Subset.rfl,by simp,by simp⟩
    let B : Finset U := {i,π (π i),π.symm (π.symm i)}
    have hb : B.card ≤ 3 := by
      have := card_insert_le i ({π (π i),π.symm (π.symm i)} : Finset U)
      have : ( {π (π i),π.symm (π.symm i)} : Finset U).card ≤ 2 := card_le_two
      unfold B
      omega
    have ho : i ∉ S \ B := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
    obtain ⟨M,hm,hc,ht⟩ := ih (S \ B) ⟨sdiff_subset,fun h => ho (h hi)⟩
    refine ⟨insert i M,insert_subset hi (hm.trans sdiff_subset),?_,?_⟩
    · rw [card_insert_of_notMem (fun h => ho (hm h))]
      have := le_card_sdiff B S
      omega
    intro a ha b hbb eq
    rcases mem_insert.mp ha with rfl | h
    · rcases mem_insert.mp hbb with rfl | h'
      · rfl
      exact False.elim ((mem_sdiff.mp (hm h')).2 (by simp [B,← eq]))
    rcases mem_insert.mp hbb with rfl | h'
    · exact False.elim ((mem_sdiff.mp (hm h)).2 (by simp [B,← eq]))
    exact ht _ h _ h' eq

def Hits (P : Family U) := ∀ D : Finset U, ∃ j M, Match (P j) D M ∧
    min D.card Dᶜ.card ≤ 24*M.card

theorem hits (U : Type) [Fintype U] [DecidableEq U] :
    ∃ P : Family U, Hits P := by
  obtain ⟨P,hP⟩ := expands U
  refine ⟨P,fun D => ?_⟩
  have hc := card_add_card_compl D
  rcases le_total D.card Dᶜ.card with h|h
  · obtain ⟨j,hj⟩ := hP D (by omega)
    obtain ⟨M,hm,hc',hs⟩ := thin (P j) (escape D (P j))
    exact ⟨j,M,⟨Or.inl (fun _ ha => mem_filter.mp (hm ha)),hs⟩,by omega⟩
  obtain ⟨j,hj⟩ := hP Dᶜ (by omega)
  obtain ⟨M,hm,hc',hs⟩ := thin (P j) (escape Dᶜ (P j))
  refine ⟨j,M,⟨Or.inr ?_,hs⟩,by omega⟩
  intro i hi
  simpa only [mem_compl,not_not] using mem_filter.mp (hm hi)

end QGCT.Quantum.Scatter
