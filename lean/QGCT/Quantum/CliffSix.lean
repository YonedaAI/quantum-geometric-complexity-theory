module

public import QGCT.Quantum.RidgeMaximal

/-!
# The six-leaf obstruction in the weighted chamber count
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q u v : Fin C.size} {Y H : Finset (Fin C.size)}
    {T : Finset (Fin n)} {e : ℕ} {U V : Finset (Fin C.size)} {t : Fin C.size}
    {W : Finset (Fin C.size)}

open scoped Classical

variable {F : Finset (Fin C.size)}

/-- There is at most one missing incoming link or one paired label
with a common predecessor in the internal set. -/
structure Six (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (T : Finset (Fin n)) (U V F : Finset (Fin C.size)) :
    Prop extends D.Halo k P X Y T U V F where
  five : V.card = 5
  four : D.edges V = 4
  linked : (T \ D.outgoing k X Y univ).card + (D.outgoing k X Y V).card ≤ 1
  screens : D.NoInterlock k X Y

namespace Six

variable (a : D.Six k P X Y T U V F)

include a

lemma six : U.card = 6 := by rw [a.width,a.five]

lemma size : T.card = 6 := by rw [a.total,a.six]

lemma gates : (U ∪ V).card = 11 := by rw [card_union_of_disjoint a.disjoint,a.six,a.five]

omit a in
def affected (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (T : Finset (Fin n)) (V : Finset (Fin C.size)) :=
  (T \ D.outgoing k X Y univ) ∪ D.outgoing k X Y V

lemma at_most_one : (affected D k X Y T V).card ≤ 1 :=
  (card_union_le _ _).trans a.linked

lemma affected_at (hi : i ∈ T) (hv : v ∈ V) (hg : g ∈ D.exits v)
    (hr : g ∈ D.readers (.input i)) : i ∈ affected D k X Y T V := by
  by_cases h : i ∈ D.outgoing k X Y univ
  swap
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
  obtain ⟨h₀,u,_,hu,he⟩ := mem_filter.mp h
  obtain ⟨_,hp⟩ := a.two (safe_reader (mem_sdiff.mp h₀).1 hr).clear.mass hr
    (he hr) (by simp)
  have eq : v = u := by
    have ht := feeds hg
    simpa [hp.deps] using ht
  exact mem_union_right _ (mem_filter.mpr ⟨h₀,u,eq ▸ hv,hu,he⟩)

lemma affected_return (hi : i ∈ T) (hg : g ∈ F) (hr : g ∈ D.readers (.input i)) :
    i ∈ affected D k X Y T V := by
  obtain ⟨v,hv,he⟩ := a.from_inside hg
  exact a.affected_at hi hv he hr

lemma shared (hi : i ∈ T) (hj : j ∈ affected D k X Y T V) (hne : i ≠ j) :
    i ∈ D.outgoing k X Y univ := by
  by_contra h
  exact hne (card_le_one.mp a.at_most_one i (mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)) j hj)

lemma returns : (F ∩ D.marks T).card ≤ 1 := by
  apply card_le_one.mpr
  intro g hg h hh
  obtain ⟨hg,hi⟩ := mem_inter.mp hg
  obtain ⟨hh,hj⟩ := mem_inter.mp hh
  obtain ⟨i,hi,hg'⟩ := mem_biUnion.mp hi
  obtain ⟨j,hj,hh'⟩ := mem_biUnion.mp hj
  have eq := card_le_one.mp a.at_most_one _ (a.affected_return hi hg hg') _ (a.affected_return hj hh hh')
  subst j
  by_contra hn
  exact a.twin_fresh (a.targets hi) hg hh ⟨hg',hh',hn⟩ hi

lemma shortcut : (U ∩ D.perimeter k X Y V).card ≤ 1 := by
  have label (g) (hg : g ∈ U ∩ D.perimeter k X Y V) :
      ∃ i ∈ T, i ∈ affected D k X Y T V ∧ g ∈ D.readers (.input i) := by
    obtain ⟨v,hv,he⟩ := mem_biUnion.mp (mem_inter.mp (mem_inter.mp hg).2).2
    obtain ⟨i,hi,hr⟩ := mem_biUnion.mp (a.marks (mem_inter.mp hg).1)
    exact ⟨_,hi,a.affected_at hi hv he hr,hr⟩
  apply card_le_one.mpr
  intro g hg h hh
  obtain ⟨i,hi,he,hg'⟩ := label _ hg
  obtain ⟨j,hj,hf,hh'⟩ := label _ hh
  have eq := card_le_one.mp a.at_most_one _ he _ hf
  exact a.unique_leaf _ (a.targets hi) _ (mem_inter.mp hg).1 _ (mem_inter.mp hh).1 hg' (eq ▸ hh')

lemma perimeter_bound :
    (D.perimeter k X Y V).card ≤ F.card + 1 := by
  have := card_sdiff_add_card_inter (D.perimeter k X Y V) U
  rw [a.border,boundarySet]
  have h := a.shortcut
  rw [inter_comm] at h
  omega

end Six

end QGCT.Quantum.Residual.Frame
