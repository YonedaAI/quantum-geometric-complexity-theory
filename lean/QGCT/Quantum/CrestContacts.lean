module

public import QGCT.Quantum.CrestMaximal

/-!
# A set with too few internal contacts splits into two closed parts
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {g h q u v : Fin C.size} {S : Finset (Fin n)} {V L : Finset (Fin C.size)}
    {s : Fin C.size} {W : Finset (Fin C.size)}

open scoped Classical

def edges (D : Frame C A π) (V : Finset (Fin C.size)) :=
  ∑ q ∈ V, (D.contacts V q).card

def splits (D : Frame C A π) (V W : Finset (Fin C.size)) :=
  ∀ q ∈ V, ∀ u ∈ V, u ∈ D.exits q → (q ∈ W ↔ u ∈ W)

lemma edges_grow (D : Frame C A π)
    (hg : g ∉ V) (hu : u ∈ V) (he : g ∈ D.exits u ∨ u ∈ D.exits g) :
    D.edges V < D.edges (insert g V) := by
  unfold edges
  rw [sum_insert hg]
  have h (v) : D.contacts V v ⊆ D.contacts (insert g V) v :=
    filter_subset_filter _ (subset_insert _ _)
  rcases he with he|he
  · have hs := sum_le_sum (s:=V) fun v _ => card_le_card (h v)
    have ht := card_pos.mpr (show (D.contacts (insert g V) g).Nonempty from
      ⟨u,mem_filter.mpr ⟨mem_insert_of_mem hu,feeds he⟩⟩)
    omega
  refine lt_of_lt_of_le (sum_lt_sum (fun v _ => card_le_card (h v)) ?_) (Nat.le_add_left _ _)
  exact ⟨u,hu,card_lt_card ⟨h u,fun hs => hg (mem_filter.mp (hs (mem_filter.mpr
    ⟨mem_insert_self _ _,feeds he⟩))).1⟩⟩

theorem edges_or_split (D : Frame C A π) (V : Finset (Fin C.size)) :
    V.card ≤ D.edges V + 1 ∨ ∃ W ⊂ V, W.Nonempty ∧ D.splits V W := by
  by_cases h : V.Nonempty
  · obtain ⟨u,hu⟩ := h
    let L := V.powerset.filter fun S => S.card ≤ D.edges S + 1
    have hm : {u} ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hu),
      by rw [card_singleton];omega⟩
    obtain ⟨W,hW,hmax⟩ := exists_max_image L card ⟨_,hm⟩
    obtain ⟨hs,hc⟩ := mem_filter.mp hW
    have hw := mem_powerset.mp hs
    by_cases he : W = V
    · exact Or.inl (he ▸ hc)
    refine Or.inr ⟨W,Finset.ssubset_iff_subset_ne.mpr ⟨hw,he⟩,
      card_pos.mp (by have := hmax _ hm;rw [card_singleton] at this;omega),?_⟩
    have grow (q) (hq : q ∈ V) (v) (hv' : v ∈ W)
        (h' : q ∈ D.exits v ∨ v ∈ D.exits q) : q ∈ W := by
      by_contra hn
      have hh := D.edges_grow hn hv' h'
      have hk : insert q W ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hq hw),
        by rw [card_insert_of_notMem hn];omega⟩
      have := hmax _ hk
      rw [card_insert_of_notMem hn] at this
      omega
    exact fun q hq v hv' hh => ⟨fun h => grow v hv' q h (.inl hh),
      fun h => grow q hq v h (.inr hh)⟩
  exact Or.inl (by rw [not_nonempty_iff_eq_empty.mp h,card_empty];omega)

end QGCT.Quantum.Residual.Frame
