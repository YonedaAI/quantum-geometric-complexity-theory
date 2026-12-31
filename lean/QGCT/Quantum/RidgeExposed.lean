module

public import QGCT.Quantum.RidgePent

/-!
# A marker must retain its other input
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {x : BitString n} {g h q u v : Fin C.size} {p : Wire n C.size}
    {b c : Bool} {Y : Finset (Fin C.size)} {S T : Finset (Fin n)} {d e : ℕ}
    {U V : Finset (Fin C.size)} {r : Fin C.size} {β : Fin n}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Pent.Comparator

variable (a : Comparator D k P X Y T b U V F β g h q u)

include a

lemma hβ : β ∈ D.selected k X Y := (mem_sdiff.mp a.label).1

lemma clean_label : β ∉ T := fun e => a.outside a.first a.color.choose_spec
  (mem_biUnion.mpr ⟨_,e,a.readers.first⟩)

lemma neq : q ≠ u := a.different a.hβ a.readers a.before a.after

lemma other_color : ∃ v ∈ V, D.Pair h (!b) (.input β) (.gate v) := by
  obtain ⟨v,hv,he⟩ := a.from_inside a.second
  obtain ⟨_,ht⟩ := a.other a.hβ a.readers a.color.choose_spec
  obtain ⟨_,hp⟩ := a.two (safe_front (a.fresh a.second)).clear.mass
    a.readers.second he (by simp)
  rw [hp.bit ht] at hp
  exact ⟨v,hv,hp⟩

lemma forced : D.FixedAt (8*P) T b 3 (.gate g) b :=
  a.sink_fixed a.first (.inr ⟨_,_,a.color.choose_spec⟩)

lemma registered : q ∈ Quad.extra D P Y T b V F := a.first_site a.first a.forced a.before

lemma initial : h ∉ D.marks T := independent.absent a.toRegular.independent
  a.targets a.hβ a.readers.swap a.clean_label

lemma marker : ∃ p, D.Pair u b (.gate h) p := by
  obtain ⟨_,_,hh⟩ := a.other_color
  obtain ⟨p,hp⟩ := a.successor a.hβ a.readers.swap hh a.after
  rw [Bool.not_not] at hp
  exact ⟨_,hp⟩

lemma not_fixed (hs : S ⊆ D.active) (hc : S.card ≤ 7) (hn : β ∉ S)
    (ht : T ⊆ S) (hu : D.FixedAt (8*P) S b d (.gate u) c) (hd : d ≤ 36) : False :=
  a.test_wide.vital a.bound a.affordable_k a.positive a.heavy a.hβ a.readers a.after hs hc hn
    (Holds.extend a.forced ht) hu hd

lemma still (hr : D.Pair u b (.gate h) p) (hf : D.FixedAt (8*P) T b d p b)
    (hd : d ≤ 35) : False :=
  a.not_fixed (S:=T) (fun _ h => active_selected (mem_sdiff.mp (a.targets h)).1)
    (a.label_cap.trans (by decide)) a.clean_label le_rfl
    (hr.swap.force a.grade hf) (by omega)

lemma no_copy (hr : D.Pair u b (.gate h) p) (hi : i ∈ D.active) (hn : i ≠ β)
    (hf : D.Holds (8*P) T b d (fun x => traceAt C x p = x i)) (hd : d ≤ 35) : False := by
  have hs : insert i T ⊆ D.active :=
    insert_subset hi (fun _ h => active_selected (mem_sdiff.mp (a.targets h)).1)
  have hp : D.FixedAt (8*P) (insert i T) b d p b := by
    apply Holds.map (Holds.join (hf.extend (subset_insert _ _))
      (D.raw (8*P) b (mem_insert_self i T)))
    exact fun _ h => h.1.trans h.2
  exact a.not_fixed hs ((card_insert_le _ _).trans (by have := a.label_cap;omega))
    (by simp [hn.symm,a.clean_label]) (subset_insert _ _) (hr.swap.force a.grade hp) (by omega)

lemma no_return (hr : r ∈ F ∩ D.marks T) (hv : v ∈ D.exits r) : v ≠ u := by
  rintro rfl
  have hn := ne_of_mem_of_not_mem (mem_inter.mp hr).2 a.initial
  have hm := (safe_front (a.fresh a.second)).step a.after
  obtain ⟨_,hp⟩ := a.two hm.clear.mass a.after hv (fun e => hn (Wire.gate.inj e))
  rw [hp.bit a.marker.choose_spec] at hp
  exact a.still hp (a.sink_fixed (mem_inter.mp hr).1 (.inl (mem_inter.mp hr).2)) (by decide)

end Pent.Comparator

end QGCT.Quantum.Residual.Frame
