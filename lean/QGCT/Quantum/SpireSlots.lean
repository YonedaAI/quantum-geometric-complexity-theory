module

public import QGCT.Quantum.SpireIncidence

/-!
# Strong regularity implies the four-thirds internal coefficient
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {g h q u v : Fin C.size} {w : Wire n C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {e : ℕ} {U V : Finset (Fin C.size)} {r s t l : Fin C.size} {τ : ℕ}
    {α : Fin n}

open scoped Classical

lemma Strong.internal (a : D.Strong k P X Y) (hu : U ⊆ D.frontline k X Y)
    (hv : V ⊆ D.rest k X Y)
    (hh : ∀ g ∈ U ∪ V, ∀ q ∈ D.rest k X Y, Wire.gate g ∈ (D.form q).deps → q ∈ V) :
    3*U.card ≤ 4*V.card := by
  have hd : Disjoint U V := disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp (hv h₂)).2 (hu h₁)
  refine D.weighted hd (hv.trans sdiff_subset) ?_ ?_
  · intro g hg
    obtain ⟨q,hq,he⟩ := a.directs (hu hg)
    exact ⟨q,mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hq).1,he⟩,
      hh _ (mem_union_left _ hg) _ hq he⟩⟩
  intro q hq
  obtain ⟨hq,hc⟩ := mem_filter.mp hq
  obtain ⟨g,hg,h,hh',ne⟩ := one_lt_card.mp hc
  obtain ⟨hg,e₁⟩ := mem_filter.mp hg
  obtain ⟨hh',e₂⟩ := mem_filter.mp hh'
  obtain ⟨u,hr,he⟩ := a.merged (hv hq) (hu hg) (hu hh') ne e₁ e₂
  have hl := (mem_sdiff.mp hr).1
  have huq : u ∈ D.exits q := mem_filter.mpr ⟨hl,he⟩
  have huv := hh _ (mem_union_right _ hq) _ hr he
  have hit : u ∈ D.exits q ∩ V := mem_inter.mpr ⟨huq,huv⟩
  have hp := card_pos.mpr (show (D.exits q ∩ V).Nonempty from ⟨u,hit⟩)
  by_contra! hn
  have none : u ∉ D.shell U V := fun hf =>
    (show (D.exits q ∩ D.shell U V).card = 0 from by omega).symm.not_lt
      (card_pos.mpr ⟨u,mem_inter.mpr ⟨huq,hf⟩⟩)
  have ht : (D.contacts U u).Nonempty :=
    card_pos.mp (Nat.pos_of_ne_zero fun e => none (mem_filter.mpr ⟨huv,Or.inl e⟩))
  obtain ⟨t,ht⟩ := ht
  obtain ⟨ht,h₁⟩ := mem_filter.mp ht
  have h₂ : u ∈ D.exits t := mem_filter.mpr ⟨hl,h₁⟩
  obtain ⟨i,hi,r,h₃⟩ := front (hu hg)
  obtain ⟨j,hj,s,h₄⟩ := front (hu hh')
  obtain ⟨α,hα,l,h₅⟩ := front (hu ht)
  have hq' := (mem_sdiff.mp (hv hq)).1
  obtain ⟨b,hb⟩ := a.join hi hj h₃ h₄ ne (mem_filter.mpr ⟨hq',e₁⟩) (mem_filter.mpr ⟨hq',e₂⟩)
  obtain ⟨c,w,hw⟩ := a.pair hα h₅
  obtain ⟨_,hs⟩ := a.successor hα h₅ hw h₂
  have nt := ne_of_mem_of_not_mem ht (disjoint_right.mp hd hq)
  obtain ⟨_,hup⟩ := a.two (hb.safe.step huq).clear.mass h₂ huq
    (fun e => nt (Wire.gate.inj e.symm))
  rw [hup.bit hs] at hup
  refine a.open_up ⟨a.toRegular,hb,hα,h₅,⟨_,hw⟩,hup,?_,?_⟩
  · intro v he h
    have h₁ := hh _ (mem_union_right _ hq) _ h (feeds he)
    have h₂ := eq_of_subset_of_card_le (singleton_subset_iff.mpr hit)
      (by rw [card_singleton];omega)
    exact le_of_eq (mem_singleton.mp (h₂.symm ▸ mem_inter.mpr ⟨he,h₁⟩))
  intro v he
  by_contra h
  have hr' := mem_sdiff.mpr ⟨live_exit he,h⟩
  have h₁ := hh _ (mem_union_right _ huv) _ hr' (feeds he)
  exact none (mem_filter.mpr ⟨huv,Or.inr ⟨v,mem_inter.mpr ⟨he,h₁⟩⟩⟩)

lemma Strong.chamber (a : D.Strong k P X Y) (τ : ℕ) :
    3*(D.trapped k X Y τ).card ≤ 4*(D.chamber k X Y τ).card := by
  apply a.internal sdiff_subset (D.chamber_sub _ _ _ _)
  intro g hg q hq he
  have hx : q ∈ D.exits g := mem_filter.mpr ⟨(mem_sdiff.mp hq).1,he⟩
  rcases mem_union.mp hg with h|h
  · by_contra hn
    obtain ⟨hf,ht⟩ := mem_sdiff.mp h
    exact ht (mem_filter.mpr ⟨hf,_,mem_sdiff.mpr ⟨hq,hn⟩,hx⟩)
  exact chamber_closed h hx hq

end QGCT.Quantum.Residual.Frame
