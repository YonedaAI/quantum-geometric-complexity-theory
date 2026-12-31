module

public import QGCT.Gap.Graph
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Vertex multicover on disjoint equal-size cliques

A block on k+2 vertices needs N units for the two smallest vertices
and at least ceil(N/2) for each of the other k vertices. Equality holds
by using floor(N/2) at one vertex and ceil(N/2) at all others.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n r k N : ℕ}

theorem pair_count (n : ℕ) : Fintype.card (Pair n) = n.choose 2 := by
  have he : (univ.filter (fun D : Finset (Fin n) => D.card = 2)) =
      (univ : Finset (Fin n)).powersetCard 2 := by
    ext D
    simp [mem_powersetCard]
  change Fintype.card {D : Finset (Fin n) // D.card = 2} = n.choose 2
  rw [Fintype.card_subtype,he,card_powersetCard,card_univ,Fintype.card_fin]

def blockIndex (r n : ℕ) : Fin r × Fin n ≃ Fin (n*r) :=
  (Equiv.prodComm _ _).trans finProdFinEquiv

def block (i : Fin r) (n : ℕ) : Fin n ↪ Fin (n*r) :=
  ⟨fun j => blockIndex r n (i,j),
   fun _ _ he => congrArg Prod.snd ((blockIndex r n).injective he)⟩

def blockEdge (p : Fin r × Pair n) : Pair (n*r) :=
  ⟨p.2.val.map (block p.1 n),by rw [card_map,p.2.property]⟩

theorem blockEdge_injective : Function.Injective (blockEdge (r := r) (n := n)) := by
  rintro ⟨i,D⟩ ⟨j,E⟩ he
  replace he : D.val.map (block i n) = E.val.map (block j n) := congrArg Subtype.val he
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < D.val.card by rw [D.property]; decide)
  have hb := mem_map_of_mem (block i n) ha
  rw [he] at hb
  obtain ⟨b,_,h⟩ := mem_map.mp hb
  have hi : j = i := congrArg Prod.fst ((blockIndex r n).injective h)
  subst j
  exact congrArg (Prod.mk i) (Subtype.ext (map_inj.mp he))

def cliques (n r : ℕ) : Graph (n*r) :=
  univ.image (blockEdge (r := r) (n := n))

@[simp] theorem cliques_card (n r : ℕ) : (cliques n r).card = r * n.choose 2 := by
  rw [cliques,card_image_of_injective _ blockEdge_injective,card_univ,
    Fintype.card_prod,Fintype.card_fin,pair_count]

theorem block_sum (a : Fin (n*r) → ℕ) :
    (∑ j, a j) = ∑ i : Fin r, ∑ j : Fin n, a (block i n j) := by
  rw [← (blockIndex r n).sum_comp a,Fintype.sum_prod_type]
  rfl

theorem cliques_cover (a : Fin (n*r) → ℕ) :
    VertexCover (cliques n r) N a ↔
    ∀ (i : Fin r) (j l : Fin n), j ≠ l → N ≤ a (block i n j) + a (block i n l) := by
  constructor
  · intro h i j l hj
    let D : Pair n := ⟨{j,l},card_eq_two.mpr ⟨j,l,hj,rfl⟩⟩
    have he := h (blockEdge (i,D)) (mem_image_of_mem _ (mem_univ _))
    change N ≤ ∑ x ∈ ({j,l} : Finset _).map (block i n), a x at he
    rw [sum_map,sum_pair hj] at he
    exact he
  intro h E he
  obtain ⟨⟨i,D⟩,_,rfl⟩ := mem_image.mp he
  obtain ⟨j,l,hj,hd⟩ := card_eq_two.mp D.property
  change N ≤ ∑ x ∈ D.val.map (block i n), a x
  rw [hd,sum_map,sum_pair hj]
  exact h i j l hj

def blockCost (k N : ℕ) := N + k * ((N+1)/2)

theorem clique_lower (a : Fin (k+2) → ℕ) (h : ∀ i j, i ≠ j → N ≤ a i + a j) :
    blockCost k N ≤ ∑ i, a i := by
  obtain ⟨i,hi,hm⟩ := exists_min_image univ a univ_nonempty
  obtain ⟨j,hj⟩ := card_pos.mp
    (show 0 < (univ.erase i).card by rw [card_erase_of_mem hi,card_univ,Fintype.card_fin]; omega)
  have hn := h j i (mem_erase.mp hj).1
  let S := (univ.erase i).erase j
  have hc : S.card = k := by
    unfold S
    rw [card_erase_of_mem hj,card_erase_of_mem hi,card_univ,Fintype.card_fin]
    omega
  have hd (l) (hl : l ∈ S) : (N+1)/2 ≤ a l := by
    have he := h l i (mem_erase.mp (mem_erase.mp hl).2).1
    have hh := hm l (mem_univ _)
    omega
  have hg := sum_le_sum hd
  rw [sum_const,hc,smul_eq_mul] at hg
  rw [← add_sum_erase univ a hi,← add_sum_erase _ a hj]
  unfold S at hg
  unfold blockCost
  omega

def blockWeight (k N : ℕ) (i : Fin (k+2)) := if i = 0 then N/2 else (N+1)/2

theorem blockWeight_sum (k N : ℕ) : ∑ i, blockWeight k N i = blockCost k N := by
  rw [Fin.sum_univ_succ]
  simp [blockWeight,blockCost,add_mul]
  omega

def cliqueWeight (k r N : ℕ) (x : Fin ((k+2)*r)) :=
  blockWeight k N ((blockIndex r (k+2)).symm x).2

@[simp] theorem cliqueWeight_block (i : Fin r) (j : Fin (k+2)) :
    cliqueWeight k r N (block i (k+2) j) = blockWeight k N j := by
  change blockWeight k N ((blockIndex r (k+2)).symm (blockIndex r (k+2) (i,j))).2 = _
  rw [Equiv.symm_apply_apply]

theorem cliqueWeight_covers (k r N : ℕ) :
    VertexCover (cliques (k+2) r) N (cliqueWeight k r N) := by
  rw [cliques_cover]
  intro i j l h
  simp only [cliqueWeight_block,blockWeight]
  split_ifs <;> omega

theorem cliques_integer (k r N : ℕ) :
    integerCost (triples (cliques (k+2) r)) N = r * blockCost k N := by
  apply le_antisymm
  · have h := (cliqueWeight_covers k r N).upper
    rw [block_sum] at h
    simpa [blockWeight_sum] using h
  obtain ⟨a,ha,he⟩ := vertex_attained (cliques (k+2) r) N
  rw [← he,block_sum]
  have hl (i : Fin r) := clique_lower (fun j => a (block i (k+2) j)) ((cliques_cover a).mp ha i)
  simpa using sum_le_sum (s := univ) (fun i _ => hl i)

end QGCT.Gap.Cover
