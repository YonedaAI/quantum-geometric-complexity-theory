module

public import QGCT.Quantum.PivotalVeto

/-!
# Counting both available readers of a displaced label

Where two inputs enter the same boundary gate at adjacent depths, the
two- and three-pin tests can force the deeper input to avoid all original
reserved readers. Both of its readers can then contribute to the price.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Pivotal

open QGCT.BooleanSemantics QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Promised (omitted Tags)

variable {m k : ℕ} {C : Circuit signature (m*m) 1}
  {A : Finset (Gain C (arcInputs m))} {i j l u : Fin (m*m)}
  {g h r s d t : Fin C.size} {w : Wire (m*m) C.size}

variable (f : Rigid A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))

open Classical in
def duplicate (A : Finset (Gain C (arcInputs m))) :=
  (omitted A).filter fun i => Stem A i ∧ ∀ g, Reads C i g → g ∉ directSet A

@[simp] lemma mem_duplicate : i ∈ duplicate A ↔
    i ∈ omitted A ∧ Stem A i ∧ ∀ g, Reads C i g → g ∉ directSet A := by
  classical
  exact mem_filter

include f hm hc in
theorem multiple (a : Lone A i g) (hj : j ∈ omitted A) (bj : Stem A j)
    (ej : Reads C j d) (eg : Feeds C d g) : j ∈ duplicate A := by
  have ij : i ≠ j := by
    rintro rfl
    obtain ⟨r,ar,hr⟩ := extra_stem hc (hamiltonian_resilient (by omega)) f bj (info hj).2.1
    exact a.2.1 (mem_refund.mpr ⟨hj,r,ar,hr,Or.inl bj⟩)
  refine mem_duplicate.mpr ⟨hj,bj,?_⟩
  intro t et ht
  obtain ⟨l,hl,el⟩ := mem_first.mp ht
  have il := ne_of_mem_of_not_mem hl (info a.1).2.1
  have jl := ne_of_mem_of_not_mem hl (info hj).2.1
  by_cases ne : d = t
  · subst t
    exact double f.toFrame hm hc a bj (retained hl) ej el jl.symm ij il.symm eg
  exact il.symm (controller f.toFrame hm hc bj ej eg a.entry.2 ij et ne el jl.symm)

include f in
theorem duplicate_refund : duplicate A ⊆ refund A := by
  intro j hj
  obtain ⟨ho,hs,hd⟩ := mem_duplicate.mp hj
  obtain ⟨g,_,_,eg,_⟩ := hs.pair
  exact mem_refund.mpr ⟨ho,g,Arm.of_stem f.toFrame hs eg,hd _ eg,Or.inl hs⟩

include f hm hc in
theorem bonuses : (refund A).card + (duplicate A).card ≤ (bonus A).card := by
  classical
  let U (i) := univ.filter (Eligible A i)
  have hU : (refund A).biUnion U ⊆ bonus A := by
    intro g hg
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp hg
    exact mem_bonus.mpr ⟨i,(mem_refund.mp hi).1,(mem_filter.mp he).2⟩
  have hd : Set.PairwiseDisjoint (↑(refund A)) U := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun _ h h' => ne (Reclaim.unique hm hc (mem_refund.mp hi).1
      (mem_refund.mp hj).1 (mem_filter.mp h).2 (mem_filter.mp h').2)
  have he (i) (hi : i ∈ refund A) :
      1+(if i ∈ duplicate A then 1 else 0) ≤ (U i).card := by
    split
    · rename_i h
      obtain ⟨_,a,hh⟩ := mem_duplicate.mp h
      obtain ⟨g,r,ne,eg,er⟩ := a.pair
      have hu (t) (e : Reads C i t) : t ∈ U i :=
        mem_filter.mpr ⟨mem_univ _,Arm.of_stem f.toFrame a e,hh _ e,Or.inl a⟩
      exact one_lt_card.mpr ⟨g,hu _ eg,r,hu _ er,ne⟩
    obtain ⟨g,hg⟩ := (mem_refund.mp hi).2
    exact card_pos.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,hg⟩⟩
  refine le_trans ?_ (card_le_card hU)
  rw [card_biUnion hd]
  have := sum_le_sum he
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole,
    filter_mem_eq_inter,inter_eq_right.mpr (duplicate_refund f)] at this
  exact this

end QGCT.Quantum.Pivotal
