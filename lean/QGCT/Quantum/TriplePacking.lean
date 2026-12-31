module

public import QGCT.Quantum.GateTriples

/-!
# Simultaneous elimination of disjoint triples

Each gate is within two incoming steps of at most four variables.
Selecting a triple removes at most twelve candidate variables from
further consideration. Charge the remaining circuit separately.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics (mix)

namespace QGCT.Quantum.Triples

variable {n : ℕ} {C : Circuit signature n 1} {D : Finset (Fin n)} {f : BooleanFunction n}

theorem pack (h : ∀ i ∈ D, Rich C i) :
    ∃ S ⊆ D, ∃ (T : Finset (Fin C.size)) (z : BitString n),
      D.card ≤ 12 * S.card ∧ T.card = 3 * S.card ∧
      ∀ g ∈ T, ∃ i ∈ S, Removable C i (z i) g := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases hd : D.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hd]
      exact ⟨∅,Subset.rfl,∅,fun _ => false,by simp⟩
    obtain ⟨i,hi⟩ := hd
    obtain ⟨b,A,ha,hA⟩ := h i hi
    let U := A.biUnion (nearby C)
    have hu : U.card ≤ 12 := by
      have h' := sum_le_card_nsmul A (fun g => (nearby C g).card) 4
        (fun g _ => nearby_card C g)
      rw [smul_eq_mul,ha] at h'
      exact card_biUnion_le.trans h'
    obtain ⟨g,hg⟩ := card_pos.mp (show 0 < A.card by omega)
    have hiu : i ∈ U := mem_biUnion.mpr ⟨g,hg,(hA g hg).1⟩
    have hlt : D \ U ⊂ D := (ssubset_iff_of_subset sdiff_subset).mpr
      ⟨i,hi,fun h' => (mem_sdiff.mp h').2 hiu⟩
    obtain ⟨S,hs,T,z,hsz,ht,hT⟩ := ih _ hlt (fun j hj => h j (mem_sdiff.mp hj).1)
    have hnot : i ∉ S := fun h' => (mem_sdiff.mp (hs h')).2 hiu
    have hdis : Disjoint A T := by
      apply disjoint_left.mpr
      intro g hg hg'
      obtain ⟨j,hj,hj'⟩ := hT g hg'
      exact (mem_sdiff.mp (hs hj)).2 (mem_biUnion.mpr ⟨g,hg,hj'.1⟩)
    refine ⟨insert i S,insert_subset hi (hs.trans sdiff_subset),A ∪ T,
      Function.update z i b,?_,?_,?_⟩
    · have hdiff := le_card_sdiff U D
      rw [card_insert_of_notMem hnot]
      omega
    · rw [card_union_of_disjoint hdis, card_insert_of_notMem hnot]
      omega
    intro g hg
    rcases mem_union.mp hg with hg | hg
    · refine ⟨i,mem_insert_self _ _,?_⟩
      rw [Function.update_self]
      exact hA g hg
    obtain ⟨j,hj,hj'⟩ := hT g hg
    have hji : j ≠ i := fun h' => hnot (h' ▸ hj)
    refine ⟨j,mem_insert_of_mem hj,?_⟩
    rwa [Function.update_of_ne hji]

theorem batch (hc : C.Computes interpretation (single f))
    (h : ∀ i ∈ D, Rich C i) (hv : ∀ S ⊆ D, ∀ z, ¬Elimination.Constant (Elimination.restrict f S z)) :
    ∃ S ⊆ D, ∃ z, D.card ≤ 12 * S.card ∧
      complexity interpretation (single (Elimination.restrict f S z)) + 3 * S.card ≤ C.size := by
  obtain ⟨S,hs,T,z,hsz,ht,hT⟩ := pack h
  refine ⟨S,hs,z,hsz,?_⟩
  rw [← ht]
  have ha : Elimination.Restriction (mix S z) := by
    intro i
    by_cases hi : i ∈ S
    · exact Or.inl ⟨z i,fun x => by simp [mix,hi]⟩
    · exact Or.inr (fun x => by simp [mix,hi])
  apply Elimination.complexity_restriction_le ha hc (hv S hs z)
  intro g hg
  obtain ⟨i,hi,h'⟩ := hT g hg
  exact h'.2 _ (fun x => by simp [mix,hi])

end QGCT.Quantum.Triples
