module

public import QGCT.Consistency.AdjacentSets

/-!
# Forward selection with no multiplicity assumptions

Greedily starting at the lowest index charges only r higher
coordinates for spacing. At most seven coordinates are charged
for potential gate conflicts, including the chosen index.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Pruning.Observer

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset
open QGCT.Gap.Slices.Full

variable {n m k r : ℕ} {i j : Fin n} {s b : Bool} {A B : Finset (Fin n)}
  {u v f : Bit n} {x y : BitString n} {D : Finset (Node n)} {g h : Node n}

variable {O : Finset (Bit n)} {T : Finset (Node n)}


variable {t : Fin n → Finset (Node n)}

theorem add_first (h : Compatible r t B)
    (hn : ∀ j ∈ B, Far r i j ∧ Disjoint (t i) (t j)) :
    Compatible r t (insert i B) := by
  constructor
  · intro a ha b hb hne
    rcases mem_insert.mp ha with rfl|hx <;> rcases mem_insert.mp hb with rfl|hb
    · exact (hne rfl).elim
    · exact (hn b hb).1
    · exact (hn a hx).1.symm
    exact h.1 hx hb hne
  intro a ha b hb hne
  rcases mem_insert.mp ha with rfl|hx <;> rcases mem_insert.mp hb with rfl|hb
  · exact (hne rfl).elim
  · exact (hn b hb).2
  · exact (hn a hx).2.symm
  exact h.2 hx hb hne

theorem forward (hd : Core D O) (ht : ∀ i ∈ A, CenteredTriple D i (t i)) (r : ℕ) :
    ∃ B ⊆ A, Compatible r t B ∧ A.card ≤ (r+7)*B.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ha : A.Nonempty
    swap
    · exact ⟨∅,empty_subset _,by simp [Compatible,Spread],by simp [not_nonempty_iff_eq_empty.mp ha]⟩
    let i := A.min' ha
    have hi : i ∈ A := A.min'_mem ha
    let E := hit D (t i) ∪ band r i
    have hi' : i ∈ E := mem_union_left _ (ht i hi).hits
    have he : E.card ≤ r+7 := (card_union_le _ _).trans ((Nat.add_le_add
      ((ht i hi).hit_le hd) (band_size r i)).trans_eq (Nat.add_comm _ _))
    have hs : A \ E ⊂ A :=
      ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hi)).2 hi'⟩
    obtain ⟨B,hb,hc,h⟩ := ih _ hs (fun j hj => ht j (mem_sdiff.mp hj).1)
    have hn : i ∉ B := fun h => (mem_sdiff.mp (hb h)).2 hi'
    refine ⟨insert i B,insert_subset_iff.mpr ⟨hi,hb.trans sdiff_subset⟩,add_first hc ?_,?_⟩
    · intro j hj
      obtain ⟨hj,he⟩ := mem_sdiff.mp (hb hj)
      constructor
      · left
        have h₀ : i ≤ j := A.min'_le j hj
        have h₁ : i ≠ j := by rintro rfl; exact he hi'
        by_contra h₂
        exact he (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by omega,by omega⟩))
      apply disjoint_left.mpr
      intro g hg hh
      exact he (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr
        ⟨g,hg,(ht j hj).triple.ancestor hh⟩⟩))
    have hsub : A ⊆ (A \ E) ∪ E := fun j hj =>
      mem_union.mpr ((em (j ∈ E)).symm.imp_left fun hh => mem_sdiff.mpr ⟨hj,hh⟩)
    rw [card_insert_of_notMem hn,mul_add,mul_one]
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add h he))

end QGCT.Consistency.Pruning.Observer
