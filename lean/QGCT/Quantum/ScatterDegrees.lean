module

public import QGCT.Quantum.ScatterBroadcast

/-!
# The two controllers and the sink are the only possible high-degree vertices
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv

namespace QGCT.Quantum.Scatter

open QGCT.Quantum.Switch QGCT.Quantum.Shield

variable {m : ℕ} {D T : Finset (Fin (m*m))} {u v : Fin m} {i j : Fin 20}

open QGCT.Quantum.Panel

variable {x y : BitString (m*m)} {k l : Fin 16}

namespace Blocks

variable (B : Blocks m)

variable {w : B.Point i → Bool}

def pool (i k) := insert (B.sink i) (B.pair i k ∪ (B.spare i)ᶜ)

include B in
lemma room : 20 ≤ m := by
  have := card_le_univ (B.spare 0)
  rwa [B.spare_card,Fintype.card_fin] at this

lemma pool_small (i k) : (B.pool i k).card < m-11 := by
  have hs := card_insert_le (B.sink i) (B.pair i k ∪ (B.spare i)ᶜ)
  have hu := card_union_le (B.pair i k) (B.spare i)ᶜ
  rw [B.pair_card,card_compl,Fintype.card_fin,B.spare_card] at hu
  have := B.room
  unfold pool
  omega

lemma out_bound (hv : v ∉ B.pair i k) :
    (neighbors false v (B.graph i k w)).card < m-11 := by
  refine lt_of_le_of_lt (card_le_card ?_) (B.pool_small i k)
  intro a ha
  have he : B.graph i k w (edge v a) = true := (mem_neighbors.mp ha).2
  rcases B.edge_iff.mp he with ⟨h,_⟩|⟨h,_⟩|⟨_,rfl⟩|⟨_,h⟩
  · exact mem_insert_of_mem (mem_union_right _ (mem_compl.mpr (B.data_iff.mp h).2.2))
  · exact False.elim (hv h)
  · exact mem_insert_self _ _
  exact mem_insert_of_mem (mem_union_left _ h)

lemma in_bound (hv : v ≠ B.sink i) :
    (neighbors true v (B.graph i k w)).card < m-11 := by
  refine lt_of_le_of_lt (card_le_card ?_) (B.pool_small i k)
  intro a ha
  have he : B.graph i k w (edge a v) = true := (mem_neighbors.mp ha).2
  rcases B.edge_iff.mp he with ⟨h,_⟩|⟨h,_⟩|⟨_,h⟩|⟨rfl,_⟩
  · exact mem_insert_of_mem (mem_union_right _ (mem_compl.mpr (B.data_iff.mp h).2.1))
  · exact mem_insert_of_mem (mem_union_left _ h)
  · exact False.elim (hv h)
  exact mem_insert_self _ _

lemma into_hubs (hv : v ∈ B.pair i k) :
    (neighbors true v (B.graph i k w)).card ≤ 1 := by
  refine (card_le_card ?_).trans (card_singleton (B.sink i)).le
  intro a ha
  have he : B.graph i k w (edge a v) = true := (mem_neighbors.mp ha).2
  rcases B.edge_iff.mp he with ⟨h,_⟩|⟨_,h⟩|⟨_,rfl⟩|⟨rfl,_⟩
  · exact False.elim ((B.data_iff.mp h).2.2 (B.pair_sub _ _ hv))
  · exact False.elim (h hv)
  · exact False.elim (B.sink_off _ _ hv)
  exact mem_singleton_self _

lemma out_sink (i k) (w : B.Point i → Bool) :
    (neighbors false (B.sink i) (B.graph i k w)).card ≤ 2 := by
  refine (card_le_card ?_).trans (B.pair_card i k).le
  intro a ha
  have he : B.graph i k w (edge (B.sink i) a) = true := (mem_neighbors.mp ha).2
  rcases B.edge_iff.mp he with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨_,h⟩
  · exact False.elim ((B.data_iff.mp h).2.1 (B.sink_mem _))
  · exact False.elim (B.sink_off _ _ h)
  · exact False.elim (h rfl)
  exact h

lemma high_iff : reaches false (some 5) v (B.graph i k w) = true ↔ v ∈ B.pair i k := by
  rw [high ((by decide : 11 ≤ 20).trans B.room)]
  constructor
  · intro he
    by_contra hv
    have := B.out_bound (w:=w) hv
    omega
  intro hv
  have hs : (B.pair i k)ᶜ ⊆ neighbors false v (B.graph i k w) := by
    intro a ha
    exact mem_neighbors.mpr ⟨(ne_of_mem_of_not_mem hv (mem_compl.mp ha)).symm,
      B.link (Or.inl ⟨hv,mem_compl.mp ha⟩)⟩
  have := card_le_card hs
  rw [card_compl,B.pair_card,Fintype.card_fin] at this
  omega

end Blocks

end QGCT.Quantum.Scatter
