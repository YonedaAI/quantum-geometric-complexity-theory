module

public import QGCT.Quantum.PanelEdges

/-!
# Recognizing precisely the six addressed vertices

The six pairs of degree thresholds are incomparable. External
neighbors of any ordinary vertex are confined to the six address
vertices, the collector and the data square.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

namespace QGCT.Quantum.Panel

open QGCT.Quantum.Switch

variable {m : ℕ} {x y z : BitString (m*m)} {u v w : Fin m}

open QGCT.Quantum.Shield

variable {X : Finset (Fin m)} {r s : Fin 6} {t : Fin 6 → Fin m}

namespace Layout

variable (L : Layout X)

variable (ht : ∀ i, t i ∈ X)
include ht

lemma out_size (r) (x) :
    (neighbors false (L.pole r) (L.graph t x)).card = m-(11-r.val) := by
  have hd : Disjoint L.H (L.aux r) := disjoint_left.mpr fun _ h h' => L.mixed h' h
  rw [L.out_set ht,card_compl,Fintype.card_fin,card_union_of_disjoint hd,
    L.hsize,L.aux_count]
  omega

lemma in_size (r) (x) :
    (neighbors true (L.pole r) (L.graph t x)).card = 6-r.val := by
  rw [L.in_set ht,card_insert_of_notMem (L.aux_off (ht r)),L.aux_count]
  omega

lemma sparse (hv : v ∉ L.H) :
    (neighbors false v (L.graph t x)).card ≤ X.card+7 := by
  have hs : neighbors false v (L.graph t x) ⊆ insert L.c (X ∪ L.H) := by
    intro u hu
    have he : L.graph t x (edge v u) = true := (mem_neighbors.mp hu).2
    rcases (L.arc_iff _ _ _ _).mp he with h|⟨r,e,_⟩|⟨r,e,_⟩|⟨_,h|h⟩
    · exact mem_insert_of_mem (mem_union_left _ h.2.1)
    · exact (hv (e.symm ▸ L.mem r)).elim
    · exact mem_insert_of_mem (mem_union_right _ (e.symm ▸ L.mem r))
    · exact mem_insert.mpr (Or.inl h.2)
    exact mem_insert_of_mem (mem_union_left _ (h.2.symm ▸ ht 0))
  have := card_insert_le L.c (X ∪ L.H)
  have := card_union_le X L.H
  have := L.hsize
  exact (card_le_card hs).trans (by omega)

omit ht in
lemma in_sparse (hv : v ∉ L.H) (hc : v ≠ L.c) :
    (neighbors true v (L.graph t x)).card ≤ X.card+7 := by
  have hs : neighbors true v (L.graph t x) ⊆ insert L.c (X ∪ L.H) := by
    intro u hu
    have he : L.graph t x (edge u v) = true := (mem_neighbors.mp hu).2
    rcases (L.arc_iff _ _ _ _).mp he with h|⟨r,e,_⟩|⟨r,e,_⟩|⟨_,h|h⟩
    · exact mem_insert_of_mem (mem_union_left _ h.1)
    · exact mem_insert_of_mem (mem_union_right _ (e.symm ▸ L.mem r))
    · exact (hv (e.symm ▸ L.mem r)).elim
    · exact (hc h.2).elim
    exact mem_insert.mpr (Or.inl h.1)
  have := card_insert_le L.c (X ∪ L.H)
  have := card_union_le X L.H
  have := L.hsize
  exact (card_le_card hs).trans (by omega)

lemma collector (x) : (neighbors false L.c (L.graph t x)).card ≤ 1 := by
  apply le_trans _ (card_singleton (t 0)).le
  apply card_le_card
  intro u hu
  have he : L.graph t x (edge L.c u) = true := (mem_neighbors.mp hu).2
  rcases (L.arc_iff _ _ _ _).mp he with h|⟨r,e,_⟩|⟨r,_,h|h⟩|⟨_,h|h⟩
  · exact (L.c_out h.1).elim
  · exact (L.c_off (e.symm ▸ L.mem r)).elim
  · exact (L.c_out (h.symm ▸ ht r)).elim
  · exact (L.spare (mem_union_right _ (L.aux_sub r h))).elim
  · exact (h.1 rfl).elim
  exact mem_singleton.mpr h.2

variable (hm : X.card+20 ≤ m)
include hm

lemma hub_exact : hub r v (L.graph t x) = true ↔ v = L.pole r := by
  rw [hub_iff]
  constructor
  · rintro ⟨ho,hi⟩
    have hv : v ∈ L.H := by
      by_contra h
      have := ho.trans (L.sparse ht h)
      omega
    obtain ⟨s,rfl⟩ := (L.poles v).mp hv
    rw [L.out_size ht] at ho
    rw [L.in_size ht] at hi
    have : s = r := by omega
    rw [this]
  intro e
  rw [e,L.out_size ht,L.in_size ht]
  omega

lemma label_exact : label r v (L.graph t x) = true ↔ v = t r := by
  rw [label_iff]
  constructor
  · rintro ⟨u,_,hu,he,hf⟩
    rw [(L.hub_exact ht hm).mp hu] at he hf
    exact ((L.in_iff ht).mp he).resolve_right ((L.out_iff ht).mp hf).2
  rintro rfl
  exact ⟨L.pole r,ne_of_mem_of_not_mem (L.mem _) (L.off (ht _)),
    (L.hub_exact ht hm).mpr rfl,(L.in_iff ht).mpr (Or.inl rfl),
    (L.out_iff ht).mpr ⟨L.off (ht _),L.aux_off (ht _)⟩⟩

end Layout

end QGCT.Quantum.Panel
