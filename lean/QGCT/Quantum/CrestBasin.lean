module

public import QGCT.Quantum.CrestContacts

/-!
# Direct readers and internal sites closed under nondirect use
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q u v : Fin C.size} {Y : Finset (Fin C.size)} {e : ℕ}
    {U V L : Finset (Fin C.size)} {r t : Fin C.size} {W : Finset (Fin C.size)} {τ : ℕ}

open scoped Classical

structure Basin (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y U V : Finset (Fin C.size)) : Prop extends D.ClearQuads k P X Y where
  direct : U ⊆ D.frontline k X Y
  middle : V ⊆ D.rest k X Y
  users : ∀ g ∈ U, D.exits g ⊆ V
  closed : ∀ g ∈ V, ∀ t ∈ D.exits g, t ∈ D.rest k X Y → t ∈ V
  unique_leaf : ∀ i ∈ D.doubles k X Y, ∀ g ∈ U, ∀ h ∈ U, g ∈ D.readers (.input i) →
    h ∈ D.readers (.input i) → g = h

lemma Escapes.basin (a : D.Escapes k P X Y τ) (h : D.ClearQuads k P X Y) :
    D.Basin k P X Y (D.trapped k X Y τ) (D.chamber k X Y τ) := by
  refine ⟨h,sdiff_subset,D.chamber_sub _ _ _ _,?_,fun _ h _ e => chamber_closed h e,?_⟩
  · intro g hg q he
    obtain ⟨hf,ht⟩ := mem_sdiff.mp hg
    by_contra hn
    exact ht (mem_filter.mpr ⟨hf,_,mem_sdiff.mpr ⟨a.toRules.external hf he,hn⟩,he⟩)
  intro i hi g hg u hu h₁ h₂
  by_contra ne
  have hs := (mem_sdiff.mp hi).1
  have hn : i ∉ D.caution k := by
    intro e
    obtain ⟨q,hq,hi'⟩ := mem_biUnion.mp e
    exact (safe_reader hs (mem_filter.mpr ⟨(mem_filter.mp hq).1,
      (mem_filter.mp hi').2⟩)).clear.free (h.heavy hq)
  obtain ⟨v,hv,hr⟩ := a.exits_double hi hn
  rw [a.twins hs ⟨h₁,h₂,ne⟩] at hr
  rcases mem_insert.mp hr with e|e
  · exact (mem_sdiff.mp hg).2 (e ▸ hv)
  exact (mem_sdiff.mp hu).2 (mem_singleton.mp e ▸ hv)

namespace Basin

variable (a : D.Basin k P X Y U V)

include a

lemma disjoint : Disjoint U V :=
  disjoint_left.mpr fun _ hg h => (mem_sdiff.mp (a.middle h)).2 (a.direct hg)

lemma next (hg : g ∈ U) : ∃ q ∈ V, D.exits g = {q} := by
  obtain ⟨i,hi,r,ht⟩ := front (a.direct hg)
  obtain ⟨q,hq⟩ := a.exit (safe_front (a.direct hg)).clear
  exact ⟨_,a.users _ hg hq,a.only_exit hi ht hq⟩

lemma split (hw : D.splits V W) (hsub : W ⊆ V) :
    ∃ L ⊆ U, D.Basin k P X Y L W ∧ D.Basin k P X Y (U \ L) (V \ W) := by
  let L := U.filter fun g => D.exits g ⊆ W
  have hl : L ⊆ U := filter_subset _ _
  refine ⟨L,hl,⟨a.toClearQuads,hl.trans a.direct,hsub.trans a.middle,
    fun _ h => (mem_filter.mp h).2,?_,fun i hi g hg h hh =>
      a.unique_leaf i hi g (hl hg) h (hl hh)⟩,
    ⟨a.toClearQuads,sdiff_subset.trans a.direct,sdiff_subset.trans a.middle,?_,?_,
      fun i hi g hg h hh => a.unique_leaf i hi g (mem_sdiff.mp hg).1 h (mem_sdiff.mp hh).1⟩⟩
  · intro g hg u hu he
    exact (hw _ (hsub hg) _ (a.closed _ (hsub hg) _ hu he) hu).mp hg
  · intro g hg u hu
    obtain ⟨hg,hg'⟩ := mem_sdiff.mp hg
    obtain ⟨q,_,hq⟩ := a.next hg
    refine mem_sdiff.mpr ⟨a.users _ hg hu,fun h => hg' (mem_filter.mpr ⟨hg,?_⟩)⟩
    rw [hq] at hu ⊢
    exact singleton_subset_iff.mpr (mem_singleton.mp hu ▸ h)
  intro g hg u hu he
  obtain ⟨hg,hn⟩ := mem_sdiff.mp hg
  have ht := a.closed _ hg _ hu he
  exact mem_sdiff.mpr ⟨ht,mt (hw _ hg _ ht hu).mpr hn⟩

end Basin

end QGCT.Quantum.Residual.Frame
