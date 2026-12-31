module

public import QGCT.Consistency.Neighborhood

/-!
# Choosing disjoint eliminations on separated coordinates

A largest admissible family covers the eligible coordinates by
its districts. The count does not use any bound on circuit
depth or the multiplicity of paths.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Pruning

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset
open QGCT.Gap.Slices.Full

variable {n m k r : ℕ} {i j : Fin n} {s b : Bool} {A B : Finset (Fin n)}
  {u v f : Bit n} {x y : BitString n} {D : Finset (Node n)} {g h : Node n}


def Spread (r : ℕ) (A : Finset (Fin n)) := (A : Set (Fin n)).Pairwise (Far r)

def Compatible (r : ℕ) (t : Fin n → Finset (Node n)) (A : Finset (Fin n)) :=
  Spread r A ∧ (A : Set (Fin n)).PairwiseDisjoint t

variable {t : Fin n → Finset (Node n)}

theorem enlarge (h : Compatible r t B) (ht : Triple D i (t i))
    (he : i ∉ B.biUnion (fun j => district r D (t j) j)) :
    Compatible r t (insert i B) := by
  have hn (j) (hj : j ∈ B) : Far r j i ∧ Disjoint (t j) (t i) := by
    have hu : i ∉ district r D (t j) j := fun h => he (mem_biUnion.mpr ⟨j,hj,h⟩)
    simp [district] at hu
    exact ⟨hu.1,disjoint_left.mpr fun g hg hi =>
      hu.2 g hg (ht.ancestor hi)⟩
  constructor
  · intro a ha b hb hne
    rcases mem_insert.mp ha with rfl|hx <;> rcases mem_insert.mp hb with rfl|hb
    · exact (hne rfl).elim
    · exact (hn b hb).1.symm
    · exact (hn a hx).1
    exact h.1 hx hb hne
  intro a ha b hb hne
  rcases mem_insert.mp ha with rfl|hx <;> rcases mem_insert.mp hb with rfl|hb
  · exact (hne rfl).elim
  · exact (hn b hb).2.symm
  · exact (hn a hx).2
  exact h.2 hx hb hne

theorem matching (hd : Essential (basis n) D f) (ht : ∀ i ∈ A, Triple D i (t i)) (r : ℕ) :
    ∃ B ⊆ A, Compatible r t B ∧ A.card ≤ (2*r+19)*B.card := by
  let choices := A.powerset.filter (Compatible r t)
  have he : (∅ : Finset (Fin n)) ∈ choices := by
    simp [choices,Compatible,Spread]
  obtain ⟨B,hb,hm⟩ := exists_max_image choices Finset.card ⟨_,he⟩
  obtain ⟨hs,hc⟩ := mem_filter.mp hb
  have hs' := mem_powerset.mp hs
  refine ⟨B,hs',hc,?_⟩
  have hu : A ⊆ B.biUnion (fun j => district r D (t j) j) := by
    intro i hi
    by_contra hn
    have hne : i ∉ B := by
      intro h
      exact hn (mem_biUnion.mpr ⟨i,h,mem_union_left _ (mem_filter.mpr
        ⟨mem_univ _,by unfold Far; omega⟩)⟩)
    have := hm (insert i B) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hi,hs'⟩),enlarge hc (ht i hi) hn⟩)
    rw [card_insert_of_notMem hne] at this
    omega
  apply (card_le_card hu).trans
  apply card_biUnion_le.trans
  exact (sum_le_sum (fun i hi => (ht i (hs' hi)).district_le hd r)).trans_eq (by simp [mul_comm])

end QGCT.Consistency.Pruning
