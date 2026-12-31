module

public import QGCT.Quantum.TideFacing

/-!
# A paired terminal is impossible at any affordable size
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n K k e P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {w : Wire n C.size} {c : Bool}
    {Y H U V B F : Finset (Fin C.size)} {S T R : Finset (Fin n)}

open scoped Classical


namespace FullBasin

variable {ρ : Fin n → Fin n} (a : D.FullBasin k P X Y T U V F)
include a

theorem paired_impossible (h : D.NoPaired k e ρ X Y)
    (hs : (U ∪ V).card ≤ e) (hi : i ∈ T) (hj : j ∈ D.doubles k X Y)
    (hn : j ∉ T) (hρ : j ≠ ρ i) (hv : v ∈ V)
    (he : D.readers (.input j) ⊆ D.exits v)
    (hs' : ∀ g ∈ V, D.exits g ⊆ (U ∪ V) ∪ D.readers (.input j)) : False := by
  obtain ⟨g,hg,hg'⟩ := a.represented hi
  have hd := a.targets hi
  have hi' := (mem_sdiff.mp hd).1
  have hj' := (mem_sdiff.mp hj).1
  have ne : i ≠ j := ne_of_mem_of_not_mem hi hn
  obtain ⟨r,hr⟩ := twins_of_double hd hg'
  obtain ⟨b,w,hb⟩ := a.pair hi' hr.swap
  obtain ⟨q,u,hu,hq',hu'⟩ := a.toRegular.facing hj he b
  have hq := a.exterior_port hj hn hv he hu.first
  have ht := a.exterior_port hj hn hv he hu.second
  have hp := a.twins hj' hu
  have hf : r ∈ D.frontline k X Y := mem_biUnion.mpr ⟨_,hd,hr.second⟩
  have hrq : r ≠ q := by
    rintro rfl
    exact ne (independent.single a.toRegular.independent hd hj hr.second hu.first)
  have hru : r ≠ u := by
    rintro rfl
    exact ne (independent.single a.toRegular.independent hd hj hr.second hu.second)
  have hc := (safe_front (a.fresh hq)).clear
  obtain ⟨t,ht'⟩ := a.exit hc
  obtain ⟨_,hw⟩ := a.successor hj' hu hq' ht'
  have hclear := ((safe_front (a.fresh hq)).step ht').clear
  have hnon := (mem_sdiff.mp (mem_sdiff.mp (a.gate_out hq ht')).1).2
  have hrt : r ≠ t := ne_of_mem_of_not_mem hf hnon
  have hqt : q ≠ t := ne_of_mem_of_not_mem (a.fresh hq) hnon
  have hut : u ≠ t := ne_of_mem_of_not_mem (a.fresh ht) hnon
  have hraw : D.readers (.input i) ⊆ insert r (U ∪ V) := by
    rw [a.twins hi' hr.swap]
    exact insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr
      (mem_insert_of_mem (mem_union_left _ hg)))
  have hoff : Disjoint (U ∪ V) {r,q,u} := by
    rw [disjoint_insert_right,disjoint_insert_right,disjoint_singleton_right]
    exact ⟨a.exposed hd hg hr,a.exterior_ne hq,a.exterior_ne ht⟩
  have hfour : ({r,q,u,t} : Finset _).card = 4 := by
    simp [card_insert_of_notMem,hrq,hru,hrt,hu.ne,hqt,hut]
  have hclose (g) (hg : g ∈ U ∪ V) : D.exits g ⊆ (U ∪ V) ∪ {q,u} := by
    rcases mem_union.mp hg with h|h
    · exact (a.users _ h).trans (subset_union_right.trans subset_union_left)
    rw [← hp]
    exact hs' g h
  let cut : D.PairedCut k e := {
    pivot := i, mate := j, inside := U ∪ V, outer := r, first := q, second := u
    source := v, bit := b, side := w, different := ne
    active := insert_subset (active_selected hi') (singleton_subset_iff.mpr (active_selected hj'))
    cheap := by simpa using And.intro (affordable hi') (affordable hj')
    cost := fun _ h => a.light h
    size := hs, raw := hraw, paired := hp, main := hb, left := hq', right := hu'
    within := mem_union_right _ hv, off := hoff
    mono := fun _ h => a.monotone_at h
    closed := hclose
    out := fun h => (a.internal_clear h).out rfl
    tail := t, bind := ⟨_,_,hw⟩
    paid := insert_subset (safe_front hf).clear.mass (insert_subset hc.mass
      (insert_subset (safe_front (a.fresh ht)).clear.mass
        (singleton_subset_iff.mpr hclear.mass)))
    four := hfour }
  apply h cut hρ
  · change Disjoint ({i,j} : Finset _) X
    simp [disjoint_insert_left,selected_avoids hi',selected_avoids hj']
  apply disjoint_left.mpr
  intro l hl
  rcases mem_insert.mp hl with rfl|hl
  · exact hclear.free
  rcases mem_union.mp hl with h|h
  · exact (a.internal_clear h).free
  change l ∈ ({r,q,u} : Finset _) at h
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · exact (safe_front hf).clear.free
  · exact hc.free
  exact (safe_front (a.fresh ht)).clear.free

end FullBasin

end QGCT.Quantum.Residual.Frame
