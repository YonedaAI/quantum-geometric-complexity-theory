module

public import QGCT.Quantum.SurplusSlots

/-!
# A local slot count for independent input labels

Only two open steps are required at a collection of inputs with no
common reader. For a gate merging two of their readers, either an
exit leaves the reader set or all of its exits are open. In the latter
case the charging argument makes the merge private, a contradiction.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Ports

variable {n : ℕ} {C : Circuit signature n 1} {E X : Finset (Fin n)}
  {A : Finset (Gain C E)} {i j l : Fin n} {g h k r s : Fin C.size}

structure Independent (A : Finset (Gain C E)) (X : Finset (Fin n)) : Prop extends Frame A where
  stem : ∀ i ∈ X, Stem A i
  distinct : ∀ i ∈ X, ∀ j ∈ X, ∀ g, Reads C i g → Reads C j g → i = j

def first (C : Circuit signature n 1) (X : Finset (Fin n)) :=
  X.biUnion fun i => readers C (.input i)

@[simp] lemma mem_first : g ∈ first C X ↔ ∃ i ∈ X, Reads C i g := by
  simp [first,readers,Reads]

def next (C : Circuit signature n 1) (X : Finset (Fin n)) :=
  (first C X)ᶜ.filter fun h => 1 < (slots C (first C X) h).card

namespace Independent

variable (f : Independent A X)
include f

lemma count : 2*X.card ≤ (first C X).card := by
  have hp : (X : Set (Fin n)).PairwiseDisjoint (fun i => readers C (.input i)) := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun _ h h' => ne (f.distinct i hi j hj _
      (mem_filter.mp h).2 (mem_filter.mp h').2)
  unfold first
  rw [card_biUnion hp]
  calc
    _ = ∑ _ ∈ X, 2 := by simp [mul_comm]
    _ ≤ _ := sum_le_sum fun i hi => by
      obtain ⟨g,r,h,eg,er⟩ := (f.stem i hi).pair
      exact one_lt_card.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,eg⟩,r,
        mem_filter.mpr ⟨mem_univ _,er⟩,h⟩

lemma clean (hg : g ∈ first C X) : OpenGate A g := by
  obtain ⟨i,hi,e⟩ := mem_first.mp hg
  exact (f.stem i hi).open1 e

lemma forward (g) (hg : g ∈ first C X) : ∃ h ∈ (first C X)ᶜ, Feeds C g h := by
  have og := f.clean hg
  obtain ⟨h,e⟩ := og.next f.normal
  refine ⟨h,mem_compl.mpr ?_,e⟩
  intro hh
  obtain ⟨i,hi,eg⟩ := mem_first.mp hg
  obtain ⟨j,hj,eh⟩ := mem_first.mp hh
  exact f.seed_no_private (f.stem j hj) eh e (f.seed_sole (f.stem i hi) eg e) og

lemma forward_both (h) (hh : h ∈ next C X) : ∃ k ∈ (first C X)ᶜ, Feeds C h k := by
  by_contra nh
  have hn (k) (e : Feeds C h k) : k ∈ first C X :=
    Classical.byContradiction fun he => nh ⟨k,mem_compl.mpr he,e⟩
  have hc : Safe A 1 (.gate h) :=
    fun k e => ⟨f.clean (hn k e),trivial⟩
  obtain ⟨g,hg,s,hs,ne⟩ := one_lt_card.mp (mem_filter.mp hh).2
  obtain ⟨dg,eg⟩ := mem_filter.mp hg
  obtain ⟨ds,es⟩ := mem_filter.mp hs
  obtain ⟨i,hi,ei⟩ := mem_first.mp dg
  obtain ⟨j,hj,ej⟩ := mem_first.mp ds
  have u : CoreMerge A i j g s h :=
    ⟨f.toFrame,f.stem _ hi,f.stem _ hj,ei,ej,ne,eg,es,hc,f.distinct i hi j hj⟩
  obtain ⟨k,e⟩ := u.open_h.next f.normal
  have hk := hn k e
  obtain ⟨z,hz,ez⟩ := mem_first.mp hk
  exact f.seed_no_private (f.stem _ hz) ez e (u.unique e) u.open_h

end Independent

end QGCT.Quantum.Ports
