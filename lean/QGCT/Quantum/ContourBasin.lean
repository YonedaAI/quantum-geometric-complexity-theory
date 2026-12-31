module

public import QGCT.Quantum.ContourTrial
public import QGCT.Quantum.RidgeFringe
public import QGCT.Quantum.RidgeTerminal

/-!
# Saturated basins of arbitrary size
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


/-- Every interior slot is occupied. No size, depth or shape bound
is imposed on the component. -/
structure FullBasin (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (T : Finset (Fin n)) (U V F : Finset (Fin C.size)) :
    Prop extends D.Basin k P X Y U V where
  width : U.card = V.card + 1
  filled : ∀ g ∈ V, (D.contacts U g).card + (D.contacts V g).card = 2
  clear : ∀ {g}, g ∈ V → D.Clear Y g
  labels : T = D.origins k X Y U
  border : F = D.boundarySet k X Y U V

lemma Halo.fullBasin (a : D.Halo k P X Y T U V F) :
    D.FullBasin k P X Y T U V F :=
  ⟨a.toBasin,a.width,a.filled,fun h => a.clear h,a.labels,a.border⟩

namespace FullBasin

variable (a : D.FullBasin k P X Y T U V F)
include a

lemma inputs_at (hg : g ∈ V) :
    ∃ q ∈ U ∪ V, ∃ u ∈ U ∪ V, q ≠ u ∧ g ∈ D.exits q ∧ g ∈ D.exits u := by
  have hs : (D.contacts U g ∪ D.contacts V g).card = 2 :=
    (card_union_of_disjoint (a.disjoint.mono (filter_subset _ _)
      (filter_subset _ _))).trans (a.filled _ hg)
  have h (u) (hu : u ∈ D.contacts U g ∪ D.contacts V g) :
      u ∈ U ∪ V ∧ g ∈ D.exits u := by
    have hl := (mem_sdiff.mp (a.middle hg)).1
    rcases mem_union.mp hu with h|h
    · exact ⟨mem_union_left _ (mem_filter.mp h).1,mem_filter.mpr ⟨hl,(mem_filter.mp h).2⟩⟩
    exact ⟨mem_union_right _ (mem_filter.mp h).1,mem_filter.mpr ⟨hl,(mem_filter.mp h).2⟩⟩
  obtain ⟨q,hq,u,hu,hn⟩ := one_lt_card.mp (show 1 < (D.contacts U g ∪ D.contacts V g).card by omega)
  exact ⟨q,(h _ hq).1,u,(h _ hu).1,hn,(h _ hq).2,(h _ hu).2⟩

lemma pair_at (hg : g ∈ V) :
    ∃ q ∈ U ∪ V, ∃ u ∈ U ∪ V, q ≠ u ∧ ∃ b, D.Pair g b (.gate q) (.gate u) := by
  obtain ⟨q,hq,u,hu,hn,e,f⟩ := a.inputs_at hg
  exact ⟨q,hq,u,hu,hn,a.two (a.clear hg).mass e f (fun t => hn (Wire.gate.inj t.symm))⟩

lemma prior (hg : g ∈ V) (he : g ∈ D.exits q) : q ∈ U ∪ V := by
  obtain ⟨u,hu,t,ht,_,_,h⟩ := a.pair_at hg
  have hh := feeds he
  rw [h.deps] at hh
  simp only [mem_insert,mem_singleton,Wire.gate.injEq] at hh
  rcases hh with rfl|rfl <;> assumption

lemma closes (hg : g ∈ V) : D.exits g ⊆ D.boundarySet k X Y U V ∪ (U ∪ V) := by
  intro u hu
  by_cases he : u ∈ U
  · exact mem_union_right _ (mem_union_left _ he)
  by_cases hd : u ∈ D.frontline k X Y
  · exact mem_union_left _ (mem_sdiff.mpr
      ⟨mem_inter.mpr ⟨hd,mem_biUnion.mpr ⟨g,hg,hu⟩⟩,he⟩)
  exact mem_union_right _ (mem_union_right _
    (a.closed _ hg _ hu (mem_sdiff.mpr ⟨live_exit hu,hd⟩)))

lemma targets : T ⊆ D.doubles k X Y := by rw [a.labels];exact Basin.origins_sub

lemma represented (hi : i ∈ T) : ∃ g ∈ U, g ∈ D.readers (.input i) := by
  rw [a.labels] at hi
  exact (mem_filter.mp hi).2

lemma marks : U ⊆ D.marks T := by rw [a.labels];exact a.marked

lemma total : T.card = U.card := by rw [a.labels,a.inputs]

lemma fresh : F ⊆ D.frontline k X Y := by
  rw [a.border]
  exact sdiff_subset.trans inter_subset_left

lemma from_inside (hg : g ∈ F) : ∃ v ∈ V, g ∈ D.exits v := by
  rw [a.border] at hg
  exact mem_biUnion.mp (mem_inter.mp (mem_sdiff.mp hg).1).2

lemma outside_inputs (hg : g ∈ F) : g ∉ U := by
  rw [a.border] at hg
  exact (mem_sdiff.mp hg).2

lemma internal_clear (hg : g ∈ U ∪ V) : D.Clear Y g :=
  (mem_union.mp hg).elim (fun h => (safe_front (a.direct h)).clear) (fun h => a.clear h)

lemma interior_exits (hg : g ∈ U ∪ V) : D.exits g ⊆ F ∪ (U ∪ V) := by
  rw [a.border]
  exact (mem_union.mp hg).elim
    (fun h => (a.users _ h).trans (subset_union_right.trans subset_union_right)) (fun h => a.closes h)

lemma below_clear (hg : g ∈ V) : g ∉ D.frontline k X Y := (mem_sdiff.mp (a.middle hg)).2

lemma gate_rule (hg : g ∈ F) :
    ∃ i ∈ D.doubles k X Y, ∃ c v, v ∈ V ∧ D.Pair g c (.input i) (.gate v) := by
  obtain ⟨i,hi,r,hr⟩ := front (a.fresh hg)
  obtain ⟨v,hv,he⟩ := a.from_inside hg
  obtain ⟨c,hp⟩ := a.two (safe_front (a.fresh hg)).clear.mass hr.first he (by simp)
  exact ⟨i,double_of_twins hi hr,c,v,hv,hp⟩

lemma gate_out (hg : g ∈ F) (hh : h ∈ D.exits g) : h ∈ D.rest k X Y \ V := by
  refine mem_sdiff.mpr ⟨a.toRules.external (a.fresh hg) hh,fun h => ?_⟩
  rcases mem_union.mp (a.prior h hh) with e|e
  · exact a.outside_inputs hg e
  exact a.below_clear e (a.fresh hg)

lemma light (hg : g ∈ U ∪ V) : D.expense (.gate g) ≤ k := by
  by_contra! h
  have ht := a.internal_clear hg
  exact ht.free (a.heavy (mem_filter.mpr ⟨D.mass_live ht.mass,
    h.trans_le (Nat.le_add_right _ _)⟩))

lemma monotone_at (hg : g ∈ U ∪ V) : ∃ b p w, D.Pair g b p w := by
  rcases mem_union.mp hg with h|h
  · obtain ⟨i,hi,r,ht⟩ := front (a.direct h)
    obtain ⟨b,w,he⟩ := a.pair hi ht
    exact ⟨_,_,_,he⟩
  obtain ⟨q,_,u,_,_,b,he⟩ := a.pair_at h
  exact ⟨_,_,_,he⟩

end FullBasin

end QGCT.Quantum.Residual.Frame
