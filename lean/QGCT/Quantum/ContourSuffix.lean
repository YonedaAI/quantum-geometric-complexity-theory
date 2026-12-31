module

public import QGCT.Quantum.ContourPay

/-!
# The suffix above an exterior common predecessor
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n K k P e : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}
    {Y H U V B F : Finset (Fin C.size)} {S T R E N : Finset (Fin n)}

open scoped Classical


variable {α : BitString n → Prop}

namespace Readers

variable (r : D.Readers k X Y)

def border (D : Frame C A π) (V F : Finset (Fin C.size)) (v : Fin C.size) :=
  F.filter fun q => ∃ u ∈ V, v < u ∧ q ∈ D.exits u

def openSites (V F : Finset (Fin C.size)) (v : Fin C.size) :=
  (border D V F v).filter fun g => ∀ q ∈ D.readers (.input (r.tag g)), v < q

def fixedSites (V F : Finset (Fin C.size)) (v h : Fin C.size) :=
  insert h (border D V F v \ r.openSites V F v)

lemma open_sub : r.openSites V F v ⊆ F := (filter_subset _ _).trans (filter_subset _ _)

lemma after (hq : q ∈ r.fixedSites V F v h) (hh : v < h) : v < q := by
  rcases mem_insert.mp hq with rfl|he
  · exact hh
  obtain ⟨_,u,_,hu,he⟩ := mem_filter.mp (mem_sdiff.mp he).1
  exact hu.trans (exit_lt he)

lemma earlier (hq : q ∈ r.fixedSites V F v h) (hne : q ≠ h) :
    q ∈ r.later F ∧ ∃ t ∈ D.readers (.input (r.tag q)), t ≤ v := by
  obtain ⟨hf,hn⟩ := mem_sdiff.mp ((mem_insert.mp hq).resolve_left hne)
  obtain ⟨hf',u,_,hu,he⟩ := mem_filter.mp hf
  have h : ¬ ∀ t ∈ D.readers (.input (r.tag q)), v < t :=
    fun h => hn (mem_filter.mpr ⟨hf,h⟩)
  push Not at h
  obtain ⟨t,ht,hv⟩ := h
  exact ⟨mem_filter.mpr ⟨hf',t,ht,hv.trans_lt (hu.trans (exit_lt he))⟩,t,ht,hv⟩

lemma blocked (a : D.FullBasin k P X Y T U V F) (hi : i ∈ D.exteriorPairs k X Y T V)
    (hq : q ∈ r.fixedSites V F v h) (hne : q ≠ h) :
    r.tag q ∉ insert i ((r.openSites V F v).image r.tag) := by
  obtain ⟨hf,t,ht,hv⟩ := r.earlier hq hne
  intro hr
  rcases mem_insert.mp hr with he|he
  · have hqf := (mem_filter.mp hf).1
    exact a.no_return hi hqf (he ▸ (r.reads _ (a.fresh hqf)).left)
  obtain ⟨g,hg,e⟩ := mem_image.mp he
  exact hv.not_gt ((mem_filter.mp hg).2 _ (e.symm ▸ ht))

end Readers

namespace FullBasin

variable (a : D.FullBasin k P X Y T U V F) (r : D.Readers k X Y)
include a

lemma cut (hi : i ∈ D.exteriorPairs k X Y T V) (p : D.OutsidePair i U V F g h v b) :
    ∃ d : D.ControlledCut i ((U ∪ V).filter (v < ·)) (r.openSites V F v)
      (r.fixedSites V F v h), d.label = r.tag := by
  let _ : Nonempty (Fin C.size) := ⟨D.out⟩
  have hu (q) (hq : q ∈ r.openSites V F v) : ∃ u ∈ V, v < u ∧ q ∈ D.exits u :=
    (mem_filter.mp (mem_filter.mp hq).1).2
  choose! f hf hv he using hu
  have h₀ := a.targets (exterior_sub hi)
  have hout (q) (hq : q ∈ F) : q ∉ U ∪ V := notMem_union.mpr
    ⟨a.outside_inputs hq,fun ht => a.below_clear ht (a.fresh hq)⟩
  refine ⟨⟨r.tag,f,r.bit,active_selected (mem_sdiff.mp h₀).1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · exact fun _ h => active_selected (mem_sdiff.mp (r.raw _ (a.fresh (r.open_sub h)))).1
  · rw [p.readers]
    exact insert_subset (mem_union_left _ (mem_filter.mpr
      ⟨mem_union_left _ p.leaf,exit_lt p.left.right⟩)) (singleton_subset_iff.mpr
        (mem_union_right _ (mem_insert_self _ _)))
  · intro q hq he
    exact a.no_return hi (r.open_sub hq) (he ▸ (r.reads _ (a.fresh (r.open_sub hq))).left)
  · exact fun _ h => a.monotone_at (mem_filter.mp h).1
  · intro q hq s hs
    obtain ⟨hq,ht⟩ := mem_filter.mp hq
    by_cases ha : s ∈ U ∪ V
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ha,ht.trans (exit_lt hs)⟩))
    have hf := (mem_union.mp (a.interior_exits hq hs)).resolve_right ha
    by_cases ho : s ∈ r.openSites V F v
    · exact mem_union_left _ (mem_union_right _ ho)
    have hv : q ∈ V := (mem_union.mp hq).resolve_left fun e =>
      ha (mem_union_right _ (a.users _ e hs))
    exact mem_union_right _ (mem_insert_of_mem (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨hf,q,hv,ht,hs⟩,ho⟩))
  · exact fun _ h e => hout _ (r.open_sub h) (mem_filter.mp e).1
  · exact fun _ h => mem_filter.mpr ⟨mem_union_right _ (hf _ h),hv _ h⟩
  · exact fun _ h => a.controlled r (r.open_sub h) (he _ h)
  · intro q hq u hu ne eq t ht
    have h := r.other a.toRegular (a.fresh (r.open_sub hq))
      (eq.symm ▸ (r.reads _ (a.fresh (r.open_sub hu))).left) ne.symm
    rw [h] at ht
    simpa using ht
  · apply disjoint_left.mpr
    intro q hq hh
    rcases mem_insert.mp hh with rfl|he
    · exact p.outer ((union_subset_union (filter_subset _ _) r.open_sub) hq)
    exact hout _ (mem_filter.mp (mem_sdiff.mp he).1).1
      (mem_filter.mp ((mem_union.mp hq).resolve_right (mem_sdiff.mp he).2)).1
  exact fun h => (a.internal_clear (mem_filter.mp h).1).out rfl

end FullBasin

end QGCT.Quantum.Residual.Frame
