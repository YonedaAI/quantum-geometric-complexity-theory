module

public import QGCT.Quantum.ResidualRegular

/-!
# Counting the required uses of single and double readers
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

variable {S T : Finset (Fin n)} {d e : ℕ} {f : Form (Wire n C.size)}

lemma twins_of_double (hi : i ∈ D.doubles k X Y) (hg : g ∈ D.readers (.input i)) :
    ∃ q, D.Twins i g q := by
  have h : 1 < (D.readers (.input i)).card := lt_of_not_ge fun e =>
    (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,e⟩)
  obtain ⟨r,hr,q,hq,hn⟩ := one_lt_card.mp h
  by_cases he : g = r
  · exact ⟨q,hg,hq,he.symm ▸ hn⟩
  exact ⟨r,hg,hr,he⟩

lemma front (hg : g ∈ D.frontline k X Y) :
    ∃ i ∈ D.selected k X Y, ∃ q, D.Twins i g q := by
  obtain ⟨i,hi,hr⟩ := mem_biUnion.mp hg
  exact ⟨i,(mem_sdiff.mp hi).1,twins_of_double hi hr⟩

lemma front_sub (D : Frame C A π) (k : ℕ)
    (X : Finset (Fin n)) (Y : Finset (Fin C.size)) :
    D.frontline k X Y ⊆ D.live :=
  biUnion_subset.mpr fun _ _ => filter_subset _ _

namespace Regular

variable (a : D.Regular k P X Y)

include a

lemma double_count :
    2*(D.doubles k X Y).card ≤ (D.frontline k X Y).card := by
  let F := fun i => D.readers (.input i)
  have hp : Set.PairwiseDisjoint ↑(D.doubles k X Y) F := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro g hg hg'
    obtain ⟨_,r⟩ := twins_of_double hi hg
    obtain ⟨_,s⟩ := twins_of_double hj hg'
    exact ne (a.unique a.test (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 r s)
  change _ ≤ ((D.doubles k X Y).biUnion F).card
  rw [card_biUnion hp]
  calc
    _ = ∑ _ ∈ D.doubles k X Y, 2 := by simp [mul_comm]
    _ ≤ _ := sum_le_sum fun i hi => show 1 < (F i).card from
      lt_of_not_ge fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)

lemma single_rate : D.binary.card+(D.singles k X Y).card ≤ D.mass.card+(D.solo k).card := by
  let S := D.singles k X Y \ D.solo k
  have hm (i) (hi : i ∈ S) : D.readers (.input i) = {D.marker i} :=
    a.marker_one (mem_filter.mp (mem_sdiff.mp hi).1).1 (mem_filter.mp (mem_sdiff.mp hi).1).2
  have hr (i) (hi : i ∈ S) : D.marker i ∈ D.readers (.input i) := by rw [hm i hi];simp
  have hs : S.card ≤ (D.mass \ D.binary).card := by
    apply card_le_card_of_injOn D.marker
    · intro i hi
      have h := (mem_filter.mp (mem_sdiff.mp hi).1).1
      refine mem_sdiff.mpr ⟨(safe_reader h (hr i hi)).clear.mass,?_⟩
      exact fun e => (mem_sdiff.mp hi).2
        (mem_filter.mpr ⟨active_selected h,affordable h,_,e,hm _ hi⟩)
    intro i hi j hj e
    exact a.private_one (mem_filter.mp (mem_sdiff.mp hi).1).1 (hm _ hi)
      (active_selected (mem_filter.mp (mem_sdiff.mp hj).1).1) (e.symm ▸ hr _ hj)
  have ht : (D.singles k X Y).card ≤ S.card + (D.solo k).card := card_le_card_sdiff_add_card
  have := card_sdiff_add_card_eq_card D.binary_mass
  omega

lemma enters (hi : i ∈ D.singles k X Y) :
    ∃ g ∈ D.rest k X Y, Wire.input i ∈ (D.form g).deps := by
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  have hm := a.marker_one hi hc
  have hu : D.marker i ∈ D.readers (.input i) := by rw [hm]; simp
  refine ⟨_,mem_sdiff.mpr ⟨(mem_filter.mp hu).1,?_⟩,(mem_filter.mp hu).2⟩
  intro hf
  obtain ⟨j,hj,r,hr⟩ := front hf
  obtain rfl := a.private_one hi hm (active_selected hj) hr.first
  have hn := hr.second
  rw [hm] at hn
  exact hr.ne (mem_singleton.mp hn).symm

lemma outside (hg : g ∈ D.live) (h : D.exits u = {g}) : g ∈ D.rest k X Y := by
  refine mem_sdiff.mpr ⟨hg,?_⟩
  intro he
  obtain ⟨i,hi,r,hr⟩ := front he
  exact a.private_source hi hr h

lemma directs (hg : g ∈ D.frontline k X Y) :
    ∃ q ∈ D.rest k X Y, Wire.gate g ∈ (D.form q).deps := by
  obtain ⟨i,hi,r,hr⟩ := front hg
  obtain ⟨q,hq⟩ := a.exit (safe_reader hi hr.first).clear
  exact ⟨q,a.outside (live_exit hq) (a.only_exit hi hr hq),feeds hq⟩

lemma merged (hq : q ∈ D.rest k X Y) (hg : g ∈ D.frontline k X Y)
    (hh : h ∈ D.frontline k X Y) (ne : g ≠ h)
    (hu : Wire.gate g ∈ (D.form q).deps) (hv : Wire.gate h ∈ (D.form q).deps) :
    ∃ t ∈ D.rest k X Y, Wire.gate q ∈ (D.form t).deps := by
  obtain ⟨i,hi,r,hr⟩ := front hg
  obtain ⟨j,hj,s,hs⟩ := front hh
  have hl := (mem_sdiff.mp hq).1
  obtain ⟨_,J⟩ := a.join hi hj hr hs ne (mem_filter.mpr ⟨hl,hu⟩) (mem_filter.mpr ⟨hl,hv⟩)
  rcases a.routed with h₀|he
  · obtain ⟨t,ht⟩ := a.exit J.safe.clear
    exact ⟨t,a.outside (live_exit ht) (J.only h₀ ht),feeds ht⟩
  exact he.beyond J

end Regular

end Frame

end QGCT.Quantum.Residual
