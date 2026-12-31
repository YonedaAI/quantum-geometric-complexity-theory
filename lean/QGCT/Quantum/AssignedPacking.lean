module

public import QGCT.Quantum.PivotOwners

/-!
# Greedy packing by earliest assigned pivot

The inductive invariant records the full oriented certificate for
each saved gate. Hence the two-rival bound applies even when the
recursive call chooses its certificates afresh.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics (mix)

namespace QGCT.Quantum.Triples

variable {n : ℕ} {C : Circuit signature n 1} {D : Finset (Fin n)} {f : BooleanFunction n}

theorem pack_assigned (h : ∀ i ∈ D, Assignable C i) :
    ∃ S ⊆ D, ∃ (T : Finset (Fin C.size)) (z : BitString n),
      D.card ≤ 3 * S.card ∧ T.card = 3 * S.card ∧
      ∀ g ∈ T, ∃ i ∈ S, ∃ R : Assigned C i, R.bit = z i ∧ g ∈ R.set := by
  classical
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases hd : D.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hd]
      exact ⟨∅,Subset.rfl,∅,fun _ => false,by simp⟩
    let P := univ.filter fun g => ∃ i ∈ D, ∃ R : Assigned C i, R.gate = g
    have hp : P.Nonempty := by
      obtain ⟨i,hi⟩ := hd
      obtain ⟨R⟩ := h i hi
      exact ⟨_,mem_filter.mpr ⟨mem_univ _,i,hi,R,rfl⟩⟩
    obtain ⟨i,hi,R,he⟩ := (mem_filter.mp (min'_mem P hp)).2
    have hmin (j) (hj : j ∈ D) (A : Assigned C j) : R.gate ≤ A.gate := by
      rw [he]
      exact min'_le _ _ (mem_filter.mpr ⟨mem_univ _,j,hj,A,rfl⟩)
    have hiu : i ∈ R.conflicts := mem_insert_self _ _
    have hlt : D \ R.conflicts ⊂ D := (ssubset_iff_of_subset sdiff_subset).mpr
      ⟨i,hi,fun h' => (mem_sdiff.mp h').2 hiu⟩
    obtain ⟨S,hs,T,z,hsz,ht,hT⟩ := ih _ hlt (fun j hj => h j (mem_sdiff.mp hj).1)
    have hnot : i ∉ S := fun h' => (mem_sdiff.mp (hs h')).2 hiu
    have hdis : Disjoint R.set T := by
      apply disjoint_left.mpr
      intro g hg hg'
      obtain ⟨j,hj,A,_,ha⟩ := hT g hg'
      obtain ⟨hjd,hjc⟩ := mem_sdiff.mp (hs hj)
      exact hjc (R.collide A (hmin j hjd A) hg ha)
    refine ⟨insert i S,insert_subset hi (hs.trans sdiff_subset),R.set ∪ T,
      Function.update z i R.bit,?_,?_,?_⟩
    · have hdiff := le_card_sdiff R.conflicts D
      have hsize := R.conflicts_card
      rw [card_insert_of_notMem hnot]
      omega
    · rw [card_union_of_disjoint hdis, card_insert_of_notMem hnot,R.triple.1]
      omega
    intro g hg
    rcases mem_union.mp hg with hg | hg
    · exact ⟨i,mem_insert_self _ _,R,by rw [Function.update_self],hg⟩
    obtain ⟨j,hj,A,he',ha⟩ := hT g hg
    have hji : j ≠ i := fun h' => hnot (h' ▸ hj)
    exact ⟨j,mem_insert_of_mem hj,A,by rwa [Function.update_of_ne hji],ha⟩

theorem batch_assigned (hc : C.Computes interpretation (single f))
    (h : ∀ i ∈ D, Assignable C i) (hv : ∀ S ⊆ D, ∀ z, ¬Elimination.Constant (Elimination.restrict f S z)) :
    ∃ S ⊆ D, ∃ z, D.card ≤ 3 * S.card ∧
      complexity interpretation (single (Elimination.restrict f S z)) + 3 * S.card ≤ C.size := by
  obtain ⟨S,hs,T,z,hsz,ht,hT⟩ := pack_assigned h
  refine ⟨S,hs,z,hsz,?_⟩
  rw [← ht]
  have ha : Elimination.Restriction (mix S z) := by
    intro i
    by_cases hi : i ∈ S
    · exact Or.inl ⟨z i,fun x => by simp [mix,hi]⟩
    · exact Or.inr (fun x => by simp [mix,hi])
  apply Elimination.complexity_restriction_le ha hc (hv S hs z)
  intro g hg
  obtain ⟨i,hi,A,hz,ha'⟩ := hT g hg
  exact (A.triple.2 g ha').2 _ (fun x => by simp [mix,hi,hz])

end QGCT.Quantum.Triples
