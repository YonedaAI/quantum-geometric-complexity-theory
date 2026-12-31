module

public import QGCT.Gap.Sharp

/-!
# A structural description of the four-clique examples

FourBlocks permits any number of isolated vertices. Every nontrivial
component is one complete graph on four vertices, with no vertex shared
by different components.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {G H : Graph n} {V W : Finset (Fin n)} {a : Fin n → ℕ}

def complete (V : Finset (Fin n)) : Graph n := univ.filter fun D => D.val ⊆ V

@[simp] theorem mem_complete {D : Pair n} : D ∈ complete V ↔ D.val ⊆ V := by
  simp [complete]

theorem complete_card (V : Finset (Fin n)) : (complete V).card = V.card.choose 2 := by
  have he : (complete V).image Subtype.val = V.powersetCard 2 := by
    ext D
    rw [mem_image,mem_powersetCard]
    constructor
    · rintro ⟨P,hp,rfl⟩
      exact ⟨mem_complete.mp hp,P.property⟩
    rintro ⟨hs,hc⟩
    exact ⟨⟨D,hc⟩,mem_complete.mpr hs,rfl⟩
  rw [← card_image_of_injective (complete V) Subtype.val_injective,he,card_powersetCard]

theorem complete_mono (h : V ⊆ W) : complete V ⊆ complete W :=
  fun _ hd => mem_complete.mpr ((mem_complete.mp hd).trans h)

theorem complete_vertex (hv : 2 ≤ V.card) {i : Fin n} (hi : i ∈ V) :
    ∃ D ∈ complete V, i ∈ D.val := by
  obtain ⟨j,hj⟩ := card_pos.mp
    (show 0 < (V.erase i).card by rw [card_erase_of_mem hi]; omega)
  let D : Pair n := ⟨{i,j},card_eq_two.mpr ⟨i,j,(mem_erase.mp hj).1.symm,rfl⟩⟩
  exact ⟨D,mem_complete.mpr (insert_subset_iff.mpr
    ⟨hi,singleton_subset_iff.mpr (mem_erase.mp hj).2⟩),mem_insert_self _ _⟩

theorem complete_disjoint (h : ∀ D ∈ G, Disjoint D.val V) : Disjoint (complete V) G := by
  apply disjoint_left.mpr
  intro D hd hg
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < D.val.card by rw [D.property]; decide)
  exact disjoint_left.mp (h D hg) hi (mem_complete.mp hd hi)

theorem complete_weight (hv : V.card = 4) (ha : VertexCover (complete V) 1 a) :
    3 ≤ ∑ i ∈ V, a i := by
  obtain ⟨i,hi,hm⟩ := exists_min_image V a (card_pos.mp (by omega))
  have hl (j) (hj : j ∈ V.erase i) : 1 ≤ a j := by
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    let D : Pair n := ⟨{i,j},card_eq_two.mpr ⟨i,j,hne.symm,rfl⟩⟩
    have hu := ha D (mem_complete.mpr (insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj'⟩))
    change 1 ≤ ∑ x ∈ ({i,j} : Finset _), a x at hu
    rw [sum_pair hne.symm] at hu
    have ht := hm j hj'
    omega
  have ho := (sum_le_sum hl).trans (sum_le_sum_of_subset (erase_subset i V))
  simpa [card_erase_of_mem hi,hv] using ho

inductive FourBlocks : Graph n → Prop where
  | empty : FourBlocks ∅
  | add (V : Finset (Fin n)) (G : Graph n) (hv : V.card = 4)
      (hd : ∀ D ∈ G, Disjoint D.val V) (hg : FourBlocks G) :
      FourBlocks (complete V ∪ G)

theorem VertexCover.mono {N : ℕ} (ha : VertexCover G N a) (hs : H ⊆ G) : VertexCover H N a :=
  fun D hd => ha D (hs hd)

theorem FourBlocks.support (hg : FourBlocks G) :
    ∃ V : Finset (Fin n), Supported G V ∧ (∀ i ∈ V, ∃ D ∈ G, i ∈ D.val) ∧
      3 * V.card = 2 * G.card ∧ 6 ∣ G.card ∧
      ∀ a, VertexCover G 1 a → G.card ≤ 2 * (∑ i ∈ V, a i) := by
  induction hg with
  | empty => exact ⟨∅,by simp [Supported],by simp,by simp,by simp,by simp⟩
  | add V G hv hd _ ih =>
    obtain ⟨W,hw,hm,he,hg,ha⟩ := ih
    have hs : Disjoint V W := by
      apply disjoint_left.mpr
      intro i hi hu
      obtain ⟨D,hD,hi'⟩ := hm i hu
      exact disjoint_left.mp (hd D hD) hi' hi
    have hu : (complete V ∪ G).card = 6 + G.card := by
      rw [card_union_of_disjoint (complete_disjoint hd),complete_card,hv]
      rfl
    refine ⟨V ∪ W,?_,?_,?_,?_,?_⟩
    · intro D hh
      rcases mem_union.mp hh with h | h
      · exact (mem_complete.mp h).trans subset_union_left
      exact (hw D h).trans subset_union_right
    · intro i hi
      rcases mem_union.mp hi with h | h
      · obtain ⟨D,hD,hi'⟩ := complete_vertex (by omega) h
        exact ⟨D,mem_union_left _ hD,hi'⟩
      obtain ⟨D,hD,hi'⟩ := hm i h
      exact ⟨D,mem_union_right _ hD,hi'⟩
    · rw [card_union_of_disjoint hs,hu]
      omega
    · rw [hu]
      exact dvd_add (dvd_refl _) hg
    · intro a h
      have hv' := complete_weight hv (h.mono subset_union_left)
      have hw' := ha a (h.mono subset_union_right)
      rw [hu,sum_union hs]
      omega

theorem Supported.two (h : Supported G V) : integerCost (triples G) 2 ≤ V.card := by
  have ha : VertexCover G 2 (fun i => if i ∈ V then 1 else 0) := by
    intro D hd
    rw [sum_ite_mem,inter_eq_left.mpr (h D hd),sum_const,D.property]
    exact le_rfl
  simpa [sum_ite_mem] using ha.upper

theorem FourBlocks.equality (hg : FourBlocks G) :
    16 * poolCost (edgePool G) = 9 * batchCost (edgePool G) 2 := by
  obtain ⟨V,hv,_,he,_,ha⟩ := hg.support
  obtain ⟨a,hu,hh⟩ := vertex_attained G 1
  have h₁ := ha a hu
  have h₂ := hv.two
  have h₃ : (∑ i ∈ V, a i) ≤ ∑ i, a i := sum_le_sum_of_subset (subset_univ _)
  refine le_antisymm (graph_cost_bound G) ?_
  rw [edgePool,ordinary_exact,integer_exact,triples_card]
  omega

end QGCT.Gap.Cover
