module

public import QGCT.Quantum.CliffSpending

/-!
# A forced gate outside the chamber has a user outside the trapped leaves
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π}
    {i j : Fin n} {g h u v : Fin C.size} {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ}
    {U V L : Finset (Fin C.size)} {r : Fin C.size} {F : Finset (Fin C.size)}

open scoped Classical

namespace Six

variable (a : D.Six k P X Y T U V F)

include a

lemma foreign (hu : u ∈ D.rest k X Y \ V) (he : r ∈ D.exits u)
    (hr : r ∈ L) (hl : L ⊆ U ∪ V) : r ∈ U :=
  (mem_union.mp (hl hr)).resolve_right fun h => (mem_sdiff.mp hu).2
    ((mem_union.mp (a.prior h he)).resolve_left fun e =>
      (mem_sdiff.mp (mem_sdiff.mp hu).1).2 (a.direct e))

lemma far_user (hu : u ∈ D.rest k X Y \ V) (he : r ∈ D.exits u)
    (hg : g ∈ U ∪ V) : r ∉ D.exits g := by
  intro h
  have hv : r ∉ V := fun hr => (mem_sdiff.mp hu).2
    ((mem_union.mp (a.prior hr he)).resolve_left fun e =>
      (mem_sdiff.mp (mem_sdiff.mp hu).1).2 (a.direct e))
  rcases mem_union.mp hg with hg|hg
  · exact hv (a.users _ hg h)
  have hp := (mem_union.mp (a.next_layer hg h)).resolve_right hv
  exact (mem_sdiff.mp hu).2 ((a.reader_unique hg h (mem_inter.mp hp).1 he).symm ▸ hg)

lemma foreign_label (hs : D.exits u ⊆ U) (hg : g ∈ D.exits u) :
    ∃ i ∈ T, i ∈ affected D k X Y T V ∧ g ∈ D.readers (.input i) := by
  have hu := hs hg
  obtain ⟨i,hi,hr⟩ := mem_biUnion.mp (a.marks hu)
  refine ⟨_,hi,?_,hr⟩
  by_cases hc : i ∈ D.outgoing k X Y univ
  swap
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hc⟩)
  obtain ⟨hi',v,_,_,he⟩ := mem_filter.mp hc
  obtain ⟨_,hp⟩ := a.two (safe_front (a.direct hu)).clear.mass hr hg (by simp)
  have eq : v = u := by
    have ht := feeds (he hr)
    simpa [hp.deps] using ht
  subst v
  obtain ⟨h,ht⟩ := twins_of_double hi' hr
  exact (ht.ne (a.unique_leaf _ hi' _ hu _ (hs (he ht.second)) hr ht.second)).elim

lemma other_user (hc : D.Clear Y u) : ∃ r ∈ D.exits u, r ∉ U := by
  by_contra! hs
  have hsub : D.exits u ⊆ U := fun _ h => hs _ h
  have h₁ := a.terminal_size hc (hsub.trans a.direct)
  obtain ⟨g,hg,h,hh,hn⟩ := one_lt_card.mp h₁
  obtain ⟨i,hi,he,hr⟩ := a.foreign_label hsub hg
  obtain ⟨j,_,he',hr'⟩ := a.foreign_label hsub hh
  have eq := card_le_one.mp a.at_most_one _ he _ he'
  exact hn (a.unique_leaf _ (a.targets hi) _ (hsub hg) _ (hsub hh) hr (eq ▸ hr'))

end Six

end QGCT.Quantum.Residual.Frame
