module

public import QGCT.Quantum.PanelSymmetry

/-!
# Reserving six addresses outside an arbitrary vertex set

Each address vertex has a different number of auxiliary in-neighbors
and a single designated reciprocal neighbor. The collector supplies
an outgoing edge for ordinary vertices. The whole square on X remains
available for arbitrary data.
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

structure Layout (X : Finset (Fin m)) where
  H : Finset (Fin m)
  D : Finset (Fin m)
  pole : Fin 6 → Fin m
  c : Fin m
  hsize : H.card = 6
  dsize : D.card = 5
  injective : Function.Injective pole
  poles : ∀ v, v ∈ H ↔ ∃ r, v = pole r
  hclean : Disjoint H X
  dclean : Disjoint D (X ∪ H)
  spare : c ∉ X ∪ H ∪ D

lemma layout (hm : X.card+20 ≤ m) : Nonempty (Layout X) := by
  obtain ⟨H,hh,hH⟩ := exists_subset_card_eq (s:=Xᶜ) (show 6 ≤ Xᶜ.card by
    rw [card_compl,Fintype.card_fin];omega)
  obtain ⟨D,hd,hD⟩ := exists_subset_card_eq (s:=(X ∪ H)ᶜ) (show 5 ≤ (X ∪ H)ᶜ.card by
    rw [card_compl,Fintype.card_fin]
    have := card_union_le X H
    omega)
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (X ∪ H ∪ D)ᶜ.card by
    rw [card_compl,Fintype.card_fin]
    have := card_union_le X H
    have := card_union_le (X ∪ H) D
    omega)
  let e := (Fintype.equivFinOfCardEq
    (show Fintype.card ↥H = 6 by rw [Fintype.card_coe,hH])).symm
  refine ⟨⟨H,D,fun r => (e r).val,c,hH,hD,
    Subtype.val_injective.comp e.injective,?_,?_,?_,mem_compl.mp hc⟩⟩
  · intro v
    constructor
    · intro hv
      exact ⟨e.symm ⟨v,hv⟩,by simp⟩
    rintro ⟨r,rfl⟩
    exact (e r).property
  · exact disjoint_left.mpr fun _ he => mem_compl.mp (hh he)
  exact disjoint_left.mpr fun _ he => mem_compl.mp (hd he)

namespace Layout

variable (L : Layout X)

lemma aux_exists (r : Fin 6) : ∃ S ⊆ L.D, S.card = 5-r.val :=
  exists_subset_card_eq (by rw [L.dsize];omega)

def aux (r : Fin 6) := (L.aux_exists r).choose

lemma aux_sub (r : Fin 6) : L.aux r ⊆ L.D := (L.aux_exists r).choose_spec.1
lemma aux_count (r : Fin 6) : (L.aux r).card = 5-r.val := (L.aux_exists r).choose_spec.2
lemma mem (r : Fin 6) : L.pole r ∈ L.H := (L.poles _).mpr ⟨r,rfl⟩
lemma outside (r : Fin 6) : L.pole r ∉ X := disjoint_left.mp L.hclean (L.mem _)
lemma off (hv : v ∈ X) : v ∉ L.H := disjoint_right.mp L.hclean hv
lemma aux_off (hv : v ∈ X) : v ∉ L.aux r :=
  fun h => disjoint_left.mp L.dclean (L.aux_sub r h) (mem_union_left _ hv)
lemma mixed (hv : v ∈ L.aux r) : v ∉ L.H :=
  fun h => disjoint_left.mp L.dclean (L.aux_sub r hv) (mem_union_right _ h)
lemma c_off : L.c ∉ L.H := fun h => L.spare
  (mem_union_left _ (mem_union_right _ h))
lemma c_out : L.c ∉ X := fun h => L.spare
  (mem_union_left _ (mem_union_left _ h))

lemma extra (hm : X.card+20 ≤ m) :
    ∃ u v, u ≠ v ∧ u ∉ X ∪ L.H ∪ L.D ∪ {L.c} ∧ v ∉ X ∪ L.H ∪ L.D ∪ {L.c} := by
  let Y := X ∪ L.H ∪ L.D ∪ {L.c}
  have hh : 1 < Yᶜ.card := by
    rw [card_compl,Fintype.card_fin]
    have := card_union_le X L.H
    have := card_union_le (X ∪ L.H) L.D
    have := card_union_le (X ∪ L.H ∪ L.D) {L.c}
    have := L.hsize
    have := L.dsize
    have := card_singleton L.c
    unfold Y
    omega
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp hh
  exact ⟨u,v,ne,mem_compl.mp hu,mem_compl.mp hv⟩

end Layout

end QGCT.Quantum.Panel
