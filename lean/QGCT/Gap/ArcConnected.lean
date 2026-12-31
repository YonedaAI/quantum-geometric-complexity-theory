module

public import QGCT.Gap.ArcStrict

/-!
# Exact ordinary shared gate count on connected graphs

Compute separately, or negate all inputs and use one
disjunction per edge. The cheaper of these two constructions
is optimal under arbitrary gate sharing.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Arc.Products

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {F : Finset (Finset (Fin n))} {A B : Finset (Fin n)} {i j : Fin n}
  {G : SimpleGraph (Fin n)}

open SimpleGraph

def negative (i : Fin n) : BooleanFunction n := fun x => !(x i)

theorem negative_cost (n : ℕ) :
    poolCost (Set.range (negative (n:=n))) ≤ n := by
  refine (Voting.range_cost _).trans ?_
  have hu : ∀ i : Fin n, complexity interpretation (single (negative i)) ≤ 1 :=
    fun i => (input i).not.complexity_le
  simpa using sum_le_sum (s:=univ) fun i _ => hu i

theorem negative_step (hf : f ∈ nand G) :
    Synthesis interpretation (Set.range negative) {f} 1 := by
  obtain ⟨i,j,_,rfl⟩ := mem_nand.mp hf
  have he : (fun x : BitString n => !(x i && x j)) =
      fun x => negative i x || negative j x := by
    funext x
    simp [negative]
  rw [he]
  have hn (k : Fin n) : Synthesis interpretation (Set.range negative) {negative k} 0 :=
    Synthesis.of_mem ⟨k,rfl⟩
  exact (hn i).or (hn j)

theorem nand_card (G : SimpleGraph (Fin n)) : Nat.card (nand G) = G.edgeSet.ncard :=
  (goals_card (edges G)).trans (edge_card G)

theorem negative_upper (G : SimpleGraph (Fin n)) :
    poolCost (nand G) ≤ G.edgeSet.ncard + n := by
  let T : Pool n := Set.range negative
  have hu := Synthesis.iUnion (fun i : ↥(nand G) => {i.val}) (fun _ => 1)
    (fun i => negative_step i.property)
  have ht : (⋃ i : ↥(nand G), ({i.val} : Pool n)) = nand G := by
    ext f; simp
  rw [ht,sum_const,smul_eq_mul,mul_one,card_univ,← Nat.card_eq_fintype_card,nand_card] at hu
  rw [Nat.add_comm]
  exact ((optimalPrice n).mono (Set.subset_union_left (s:=nand G) (t:=T))).trans
    ((Voting.synthesis_cost hu).trans (Nat.add_le_add_right (negative_cost _) _))

theorem connected_incidence (hc : G.Connected) : (incidence (edges G)).Connected := by
  rwa [edge_graph]

theorem connected_price (hc : G.Connected) (hd : n ≤ G.edgeSet.ncard) :
    ((G.edgeSet.ncard + (n-1) : ℕ):ℝ) + (↑(G.edgeSet.ncard + 1 - n : ℕ) : ℝ) /
      scale n G.edgeSet.ncard ≤ maximumPrice (nand G) := by
  have hu := (edge_clutter G).gain (connected_incidence hc)
    (fun _ ha => (edges_size ha).ge) (by rwa [edge_card])
  rwa [edge_card] at hu

theorem connected_batch (hc : G.Connected) (hd : n ≤ G.edgeSet.ncard) (N : ℕ) :
    N * (scale n G.edgeSet.ncard * (G.edgeSet.ncard + (n-1)) + (G.edgeSet.ncard + 1 - n)) ≤
      batchCost (nand G) N * scale n G.edgeSet.ncard := by
  have hu := (edge_clutter G).premium_batch (connected_incidence hc)
    (fun _ ha => (edges_size ha).ge) (by rwa [edge_card]) N
  rwa [edge_card] at hu

theorem dense (hc : G.Connected) (hd : n ≤ G.edgeSet.ncard) :
    poolCost (nand G) = G.edgeSet.ncard + n := by
  refine le_antisymm (negative_upper G) ?_
  have hu := (edge_clutter G).dense_lower (connected_incidence hc)
    (fun _ ha => (edges_size ha).ge) (by rwa [edge_card])
  rwa [edge_card] at hu

theorem connected (hc : G.Connected) :
    poolCost (nand G) = min (2*G.edgeSet.ncard) (G.edgeSet.ncard + n) := by
  apply le_antisymm (le_min (nand_upper G) (negative_upper G))
  by_cases hd : n ≤ G.edgeSet.ncard
  · rw [dense hc hd]
    exact min_le_right _ _
  obtain ⟨r⟩ := hc.nonempty
  let p := (edge_clutter G).demand.root (linked _) (connected_incidence hc) r
  have hu := price_le_batch p.price Nat.one_pos (nand G) 1
  rw [one_mul,mul_one,batchCost_one] at hu
  have he : Nat.card (nand G) + (n-1) ≤ poolCost (nand G) := p.total.trans hu
  rw [nand_card] at he
  omega

end QGCT.Gap.Library.Arc.Products
