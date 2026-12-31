module

public import QGCT.Quantum.ContourBasin

/-!
# Exterior common predecessors exclude returning labels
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


def exteriorPairs (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (T : Finset (Fin n)) (V : Finset (Fin C.size)) :=
  (T ∩ D.outgoing k X Y univ) \ D.outgoing k X Y V

/-- A common precursor supplies both raw readers. Only the first reader
belongs to the basin. -/
structure OutsidePair (D : Frame C A π) (i : Fin n) (U V F : Finset (Fin C.size))
    (g h v : Fin C.size) (b : Bool) : Prop where
  leaf : g ∈ U
  outer : h ∉ (U ∪ V) ∪ F
  source : v ∉ U ∪ V
  left : D.Pair g b (.input i) (.gate v)
  right : D.Pair h (!b) (.input i) (.gate v)
  readers : D.readers (.input i) = {g,h}

namespace FullBasin

variable (a : D.FullBasin k P X Y T U V F)
include a

omit a in
lemma exterior_sub : D.exteriorPairs k X Y T V ⊆ T := sdiff_subset.trans inter_subset_left

lemma count :
    (D.incoming k X Y U).card ≤ (D.exteriorPairs k X Y T V).card +
      (D.outgoing k X Y V).card := by
  rw [a.labels]
  exact card_le_card_sdiff_add_card

lemma no_return (hi : i ∈ D.exteriorPairs k X Y T V)
    (hg : g ∈ F) (hr : g ∈ D.readers (.input i)) : False := by
  obtain ⟨v,hv,he⟩ := a.from_inside hg
  obtain ⟨h,hn⟩ := mem_sdiff.mp hi
  obtain ⟨h₀,u,_,hu,hh⟩ := mem_filter.mp (mem_inter.mp h).2
  obtain ⟨_,hp⟩ := a.two (safe_reader (mem_sdiff.mp h₀).1 hr).clear.mass hr
    (hh hr) (by simp)
  have eq : v = u := by
    have ht := feeds he
    simpa [hp.deps] using ht
  exact hn (mem_filter.mpr ⟨h₀,u,eq ▸ hv,hu,hh⟩)

lemma external_pair (hi : i ∈ D.exteriorPairs k X Y T V) :
    ∃ g h v b, D.OutsidePair i U V F g h v b := by
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
  obtain ⟨hj,hk⟩ := mem_inter.mp hm
  obtain ⟨h₀,v,_,hv,he⟩ := mem_filter.mp hk
  obtain ⟨g,hg,hr⟩ := a.represented hj
  obtain ⟨h,hh⟩ := twins_of_double h₀ hr
  have hs := (mem_sdiff.mp h₀).1
  obtain ⟨b,hb⟩ := a.toRules.two (safe_reader hs hr).clear.mass hr (he hr) (by simp)
  obtain ⟨c,hc⟩ := a.toRules.two (safe_reader hs hh.second).clear.mass hh.second (he hh.second)
    (by simp)
  obtain ⟨_,ht⟩ := a.other hs hh hb
  have eq := hc.bit ht
  refine ⟨g,h,v,b,hg,?_,?_,hb,eq ▸ hc,a.twins hs hh⟩
  · refine notMem_union.mpr ⟨notMem_union.mpr ⟨?_,?_⟩,fun h => a.no_return hi h hh.second⟩
    · exact fun e => hh.ne (a.unique_leaf _ h₀ _ hg _ e hr hh.second)
    exact fun e => a.below_clear e (front_of_twins hs hh.swap)
  refine notMem_union.mpr ⟨?_,fun e => hn (mem_filter.mpr ⟨h₀,v,e,hv,he⟩)⟩
  exact fun e => a.below_clear (a.users _ e (he hr)) (a.direct hg)

lemma returns :
    (F ∩ D.marks T).card + (D.exteriorPairs k X Y T V).card ≤ T.card := by
  have h (g) (hg : g ∈ F ∩ D.marks T) : ∃ i ∈ T, g ∈ D.readers (.input i) :=
    mem_biUnion.mp (mem_inter.mp hg).2
  have hT : T.Nonempty := card_pos.mp (by rw [a.total,a.width];omega)
  let _ : Nonempty (Fin n) := ⟨hT.choose⟩
  choose! f hf hr using h
  have h₁ : (F ∩ D.marks T).card ≤ (T \ D.exteriorPairs k X Y T V).card := by
    apply card_le_card_of_injOn f
    · exact fun g hg => mem_sdiff.mpr ⟨hf _ hg,fun hi =>
        a.no_return hi (mem_inter.mp hg).1 (hr _ hg)⟩
    intro g hg u hu he
    obtain ⟨q,hq,hq'⟩ := a.represented (hf _ hg)
    have hd := a.targets (hf _ hg)
    have hne : q ≠ g := ne_of_mem_of_not_mem hq (a.outside_inputs (mem_inter.mp hg).1)
    have hn : u ≠ q := (ne_of_mem_of_not_mem hq (a.outside_inputs (mem_inter.mp hu).1)).symm
    have ht : u ∈ D.readers (.input (f g)) := he.symm ▸ hr _ hu
    rw [a.twins (mem_sdiff.mp hd).1 ⟨hq',hr _ hg,hne⟩] at ht
    exact (mem_singleton.mp ((mem_insert.mp ht).resolve_left hn)).symm
  exact (Nat.add_le_add_right h₁ _).trans_eq (card_sdiff_add_card_eq_card exterior_sub)

end FullBasin

end QGCT.Quantum.Residual.Frame
