module

public import QGCT.Gap.LocalStability

/-!
# Sharp stability and equality for graph pools

Deleting at most 8·(9P−8C) edges leaves only disjoint complete
four-vertex components and isolated vertices. Equality in the 9/8 ratio
therefore holds exactly on this family. The constant 8 in the deletion
estimate is necessary, already for a five-vertex clique.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {G L H : Graph n} {V W : Finset (Fin n)} {a : Fin n → ℕ}

theorem near_away_disjoint (hl : L ⊆ near G W) (hh : H ⊆ away G W) : Disjoint L H :=
  disjoint_left.mpr fun _ hd he => (mem_filter.mp (hl hd)).2 (mem_filter.mp (hh he)).2

theorem greedy_stable (h : Supported G V) :
    ∃ C H, Touches G C ∧ H ⊆ G ∧ FourBlocks H ∧
      G.card + 64 * C.card ≤ H.card + 4*(9*V.card + 2*G.card) := by
  induction V using Finset.strongInductionOn generalizing G with
  | _ V ih =>
    by_cases hv : V.Nonempty
    · obtain ⟨i,hi,hm⟩ := exists_min_image V (degree G) hv
      let W := closed G i
      have hs : W ⊆ V := h.closed hi
      have hw : W.Nonempty := ⟨i,mem_insert_self _ _⟩
      obtain ⟨S,H,ha,hh,hf,hb⟩ := ih _ (sdiff_ssubset hs hw) (h.away W)
      obtain ⟨L,hl,hk,hn⟩ := local_keep h hi hm
      have hg : L ∪ H ⊆ G := union_subset
        (hl.trans (filter_subset _ _)) (hh.trans (filter_subset _ _))
      refine ⟨_,_,ha.glue (neighbors_touch G i),hg,hk H hh hf,?_⟩
      rw [card_union_of_disjoint (near_away_disjoint hl hh)]
      have h₂ := away_near G W
      have h₃ := card_sdiff_add_card_eq_card hs
      have h₄ := card_union_le S (neighbors G i)
      unfold W at *
      omega
    refine ⟨∅,∅,fun D hd => ?_,empty_subset _,FourBlocks.empty,by simp; omega⟩
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < D.val.card by rw [D.property]; decide)
    exact (hv ⟨i,h D hd hi⟩).elim

theorem graph_stable_nat (G : Graph n) :
    ∃ H ⊆ G, FourBlocks H ∧
      G.card + 64 * poolCost (edgePool G) ≤ H.card + 36 * batchCost (edgePool G) 2 := by
  obtain ⟨a,ha,he⟩ := vertex_attained G 2
  obtain ⟨C,H,hc,hs,hf,hb⟩ := greedy_stable ha.middle_supported
  refine ⟨H,hs.trans (filter_subset _ _),hf,?_⟩
  have hu := (hc.glue (near_touches G (high a))).upper
  have hd := card_union_le C (high a)
  have hn := away_near G (high a)
  have hw := cover_weight a
  rw [edgePool,ordinary_exact,integer_exact,triples_card]
  omega

def deficit (G : Graph n) : ℝ :=
  9 * maximumPrice (edgePool G) - 8 * (poolCost (edgePool G) : ℝ)

theorem deficit_nonneg (G : Graph n) : 0 ≤ deficit G := sub_nonneg.mpr (graph_ratio G)

theorem graph_stability (G : Graph n) :
    ∃ H ⊆ G, FourBlocks H ∧ ((G \ H).card : ℝ) ≤ 8 * deficit G := by
  obtain ⟨H,hs,hf,hb⟩ := graph_stable_nat G
  refine ⟨H,hs,hf,?_⟩
  have hc := card_sdiff_add_card_eq_card hs
  have hu : ((G \ H).card : ℝ) + 64 * (poolCost (edgePool G) : ℝ) ≤
      36 * (batchCost (edgePool G) 2 : ℝ) := by
    exact_mod_cast (show (G \ H).card + 64 * poolCost (edgePool G) ≤
      36 * batchCost (edgePool G) 2 by omega)
  unfold deficit
  linarith only [hu,graph_two_optimal G]

theorem graph_equality_iff (G : Graph n) :
    8 * (poolCost (edgePool G) : ℝ) = 9 * maximumPrice (edgePool G) ↔ FourBlocks G := by
  constructor
  · intro he
    obtain ⟨H,hs,hf,hb⟩ := graph_stability G
    rw [deficit,he,sub_self,mul_zero] at hb
    have hd : (G \ H).card ≤ 0 := by exact_mod_cast hb
    have hc := card_sdiff_add_card_eq_card hs
    rwa [eq_of_subset_of_card_le hs (by omega)] at hf
  intro hf
  have hh : 16 * (poolCost (edgePool G) : ℝ) = 9 * (batchCost (edgePool G) 2 : ℝ) :=
    by exact_mod_cast hf.equality
  linarith only [hh,graph_two_optimal G]

theorem five_deficit : deficit (cliques 5 1) = 1/2 := by
  change 9 * maximumPrice (cliquePool 3 1) - 8 * (poolCost (cliquePool 3 1) : ℝ) = _
  rw [clique_price,clique_cost,show (3+2:ℕ).choose 2 = 10 by decide]
  norm_num

theorem graph_stability_sharp (c : ℝ) :
    (∀ (n : ℕ) (G : Graph n), ∃ H ⊆ G, FourBlocks H ∧
      ((G \ H).card : ℝ) ≤ c * deficit G) ↔ 8 ≤ c := by
  constructor
  · intro h
    obtain ⟨H,hs,hf,hb⟩ := h _ (cliques 5 1)
    obtain ⟨V,_,_,hv,hd,_⟩ := hf.support
    have hu := card_le_univ V
    rw [Fintype.card_fin] at hu
    have hc := card_sdiff_add_card_eq_card hs
    rw [cliques_card,show (5 : ℕ).choose 2 = 10 by decide] at hc
    have hh : (4 : ℝ) ≤ ((cliques 5 1 \ H).card : ℝ) := by
      exact_mod_cast (show 4 ≤ (cliques 5 1 \ H).card by omega)
    rw [five_deficit] at hb
    linarith only [hh,hb]
  intro h n G
  obtain ⟨H,hs,hf,hb⟩ := graph_stability G
  exact ⟨H,hs,hf,hb.trans (mul_le_mul_of_nonneg_right h (deficit_nonneg G))⟩

end QGCT.Gap.Cover
