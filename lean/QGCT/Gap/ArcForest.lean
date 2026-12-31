module

public import QGCT.Gap.ArcProducts
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Exact simultaneous NAND complexity on every forest

Charge one unit per output and one per non-root vertex.
The forest identity makes these counts equal. The same
value is achieved at every batch size.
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

def edges (G : SimpleGraph (Fin n)) := G.edgeFinset.image Sym2.toFinset

def nand (G : SimpleGraph (Fin n)) := goals (edges G)

theorem edge_card (G : SimpleGraph (Fin n)) : (edges G).card = G.edgeSet.ncard := by
  have hi : Function.Injective (Sym2.toFinset (α:=Fin n)) := by
    intro e f he
    apply Sym2.ext
    intro i
    rw [← Sym2.mem_toFinset,← Sym2.mem_toFinset,he]
  rw [edges,card_image_of_injective _ hi,edgeFinset_card,← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card]

theorem edge_iff : A ∈ edges G ↔ ∃ i j, G.Adj i j ∧ A = {i,j} := by
  constructor
  · intro ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    induction e using Sym2.ind with
    | mk i j => exact ⟨i,j,(G.mem_edgeSet).mp (mem_edgeFinset.mp he),Sym2.toFinset_mk_eq⟩
  rintro ⟨i,j,he,rfl⟩
  exact mem_image.mpr ⟨_,mem_edgeFinset.mpr ((G.mem_edgeSet).mpr he),Sym2.toFinset_mk_eq⟩

theorem edges_size (ha : A ∈ edges G) : A.card = 2 := by
  obtain ⟨i,j,he,rfl⟩ := edge_iff.mp ha
  exact card_pair he.ne

theorem edge_clutter (G : SimpleGraph (Fin n)) : Clutter (edges G) :=
  uniform (by decide : 0 < 2) (fun _ ha => edges_size ha)

theorem edge_graph (G : SimpleGraph (Fin n)) : incidence (edges G) = G := by
  ext i j
  constructor
  · rintro ⟨hne,A,ha,hi,hj⟩
    obtain ⟨u,v,he,rfl⟩ := edge_iff.mp ha
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · contradiction
    · exact he
    · exact he.symm
    contradiction
  intro he
  exact ⟨he.ne,{i,j},edge_iff.mpr ⟨i,j,he,rfl⟩,by simp,by simp⟩

theorem edge_sum (G : SimpleGraph (Fin n)) : ∑ A ∈ edges G, A.card = 2*G.edgeSet.ncard := by
  rw [sum_congr rfl (fun A h => edges_size (G:=G) (A:=A) h),sum_const,
    smul_eq_mul,edge_card,Nat.mul_comm]

theorem pair (i j : Fin n) : term {i,j} = fun x => !(x i && x j) := by
  funext x
  simp [term,positive]

theorem mem_nand {f : BooleanFunction n} :
    f ∈ nand G ↔ ∃ i j, G.Adj i j ∧ f = fun x => !(x i && x j) := by
  constructor
  · rintro ⟨A,ha,rfl⟩
    obtain ⟨i,j,hh,rfl⟩ := edge_iff.mp ha
    exact ⟨i,j,hh,pair i j⟩
  rintro ⟨i,j,he,rfl⟩
  exact ⟨_,edge_iff.mpr ⟨i,j,he,rfl⟩,pair i j⟩

theorem nand_price (G : SimpleGraph (Fin n)) :
    ∃ p : SubmodPrice n 1, G.edgeSet.ncard + rank G ≤ p.value (nand G) := by
  simpa only [edge_card,edge_graph,nand] using (edge_clutter G).price

theorem nand_lower (G : SimpleGraph (Fin n)) : G.edgeSet.ncard + rank G ≤ poolCost (nand G) := by
  simpa only [edge_card,edge_graph,nand] using (edge_clutter G).lower

theorem nand_upper (G : SimpleGraph (Fin n)) : poolCost (nand G) ≤ 2*G.edgeSet.ncard :=
  (upper (edge_clutter G).live).trans_eq (edge_sum G)

theorem forest_rank (h : G.IsAcyclic) : rank G = G.edgeSet.ncard := by
  have he := h.ncard_edgeSet_add_card_connectedComponent
  rw [Nat.card_fin] at he
  unfold rank
  omega

theorem forest (h : G.IsAcyclic) :
    poolCost (nand G) = 2*G.edgeSet.ncard ∧
    maximumPrice (nand G) = 2*G.edgeSet.ncard ∧
    ∀ N, batchCost (nand G) N = N*(2*G.edgeSet.ncard) := by
  have he : ∑ A ∈ edges G, A.card ≤ (edges G).card + rank (incidence (edges G)) := by
    rw [edge_sum,edge_card,edge_graph,forest_rank h,two_mul]
  have hh := (edge_clutter G).sharp he
  rw [edge_sum,← Nat.cast_sum,edge_sum,Nat.cast_mul,Nat.cast_ofNat] at hh
  exact hh

end QGCT.Gap.Library.Arc.Products
