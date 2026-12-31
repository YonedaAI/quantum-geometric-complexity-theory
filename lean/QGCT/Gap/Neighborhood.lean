module

public import QGCT.Gap.GraphParity

/-!
# Counting the edges removed by a closed neighborhood

If a minimum-degree vertex has k neighbors, its closed neighborhood
meets at least k(k+1)/2 edges by double counting. Selecting the neighbors
covers all such edges.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {i : Fin n}

def Supported (G : Graph n) (V : Finset (Fin n)) : Prop := ∀ D ∈ G, D.val ⊆ V
def Touches (G : Graph n) (V : Finset (Fin n)) : Prop := ∀ D ∈ G, ∃ i ∈ D.val, i ∈ V
def degree (G : Graph n) (i : Fin n) := (G.filter (fun D => i ∈ D.val)).card

def neighbors (G : Graph n) (i : Fin n) : Finset (Fin n) :=
  (G.filter (fun D => i ∈ D.val)).biUnion fun D => D.val.erase i

def closed (G : Graph n) (i : Fin n) := insert i (neighbors G i)

def away (G : Graph n) (V : Finset (Fin n)) : Graph n :=
  G.filter fun D => Disjoint D.val V

def near (G : Graph n) (V : Finset (Fin n)) : Graph n :=
  G.filter fun D => ¬ Disjoint D.val V

theorem away_near (G : Graph n) (V : Finset (Fin n)) :
    (away G V).card + (near G V).card = G.card :=
  card_filter_add_card_filter_not _

theorem Supported.away (h : Supported G V) (W : Finset (Fin n)) :
    Supported (away G W) (V \ W) := by
  intro D hd i hi
  obtain ⟨hg,hw⟩ := mem_filter.mp hd
  exact mem_sdiff.mpr ⟨h D hg hi,disjoint_left.mp hw hi⟩

theorem Supported.closed (h : Supported G V) (hi : i ∈ V) :
    Cover.closed G i ⊆ V := by
  apply insert_subset_iff.mpr
  refine ⟨hi,fun j hj => ?_⟩
  obtain ⟨D,hd,he⟩ := mem_biUnion.mp hj
  exact h D (mem_filter.mp hd).1 (mem_erase.mp he).2

theorem neighbors_le (G : Graph n) (i : Fin n) : (neighbors G i).card ≤ degree G i := by
  apply card_biUnion_le.trans
  have he (D : Pair n) (hd : D ∈ G.filter (fun D => i ∈ D.val)) : (D.val.erase i).card = 1 := by
    rw [card_erase_of_mem (mem_filter.mp hd).2,D.property]
  rw [sum_const_nat he,Nat.mul_one]
  exact le_rfl

theorem closed_card (G : Graph n) (i : Fin n) :
    (closed G i).card = (neighbors G i).card + 1 := by
  apply card_insert_of_notMem
  intro h
  obtain ⟨D,_,hd⟩ := mem_biUnion.mp h
  exact (mem_erase.mp hd).1 rfl

theorem neighbors_touch (G : Graph n) (i : Fin n) :
    Touches (near G (closed G i)) (neighbors G i) := by
  intro D hd
  obtain ⟨hg,hn⟩ := mem_filter.mp hd
  obtain ⟨j,hj,hw⟩ := not_disjoint_iff.mp hn
  rcases mem_insert.mp hw with rfl | hm
  · have he : (D.val.erase j).Nonempty := by
      rw [← card_pos,card_erase_of_mem hj,D.property]
      decide
    obtain ⟨k,hk⟩ := he
    exact ⟨k,(mem_erase.mp hk).2,mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨hg,hj⟩,hk⟩⟩
  exact ⟨j,hj,hm⟩

theorem degree_sum (G : Graph n) : ∑ i, degree G i = 2 * G.card := by
  have he (i : Fin n) : degree G i = ∑ D ∈ G, if i ∈ D.val then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    rfl
  have hd (D : Pair n) : (∑ i : Fin n, if i ∈ D.val then 1 else 0 : ℕ) = 2 := by
    simp [sum_ite_mem,D.property]
  simp only [he]
  rw [sum_comm,sum_const_nat (fun D _ => hd D),Nat.mul_comm]

theorem near_degree (G : Graph n) (hi : i ∈ V) : degree (near G V) i = degree G i := by
  unfold degree
  congr 1
  ext D
  simp only [near,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,not_disjoint_iff.mpr ⟨i,h.2,hi⟩⟩,h.2⟩⟩

theorem closed_edges (h : Supported G V) (hi : i ∈ V)
    (hm : ∀ j ∈ V, degree G i ≤ degree G j) :
    (neighbors G i).card * ((neighbors G i).card+1) ≤ 2 * (near G (closed G i)).card := by
  let W := closed G i
  have hu (j) (hj : j ∈ W) : (neighbors G i).card ≤ degree (near G W) j := by
    rw [near_degree _ hj]
    exact (neighbors_le G i).trans (hm j (h.closed hi hj))
  have hb := (sum_le_sum hu).trans (sum_le_sum_of_subset (subset_univ W))
  rw [degree_sum,sum_const,smul_eq_mul,show W.card = _ from closed_card G i,Nat.mul_comm] at hb
  exact hb

end QGCT.Gap.Cover
