module

public import QGCT.Gap.FullReadout

/-!
# Exact direct sums for parity blocks

A partition of n inputs into r nonempty blocks needs exactly
4(n−r) gates to supply all r parities, with unrestricted sharing.
The same argument gives the full weighted optimum when negations
cost at most as much as binary gates.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Full

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {ι : Type*} {S : Finset ι} {B : ι → Finset (Fin n)}

def blocks (S : Finset ι) (B : ι → Finset (Fin n)) : Pool n :=
  {f | ∃ i ∈ S, f = parityOn (B i)}

theorem block_plan (h : ∀ i ∈ S, (B i).Nonempty) :
    ∃ k, ∃ p : Program signature n k, blocks S B ⊆ available interpretation p ∧
      k = 4*(∑ i ∈ S, ((B i).card-1)) ∧
      ∀ w, p.cost w = pairPrice w * (∑ i ∈ S, ((B i).card-1)) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0,.empty,by simp [blocks],by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨k,p,hp,hk,hc⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    obtain ⟨l,q,hq,hu,hl,hw⟩ := append_readout _ (h i (mem_insert_self _ _)) primary p
      (fun j _ => ⟨.input j,rfl⟩)
    rw [sum_insert hi]
    refine ⟨l,q,?_,by omega,?_⟩
    · rintro _ ⟨j,hj,rfl⟩
      rcases mem_insert.mp hj with rfl | hj
      · exact hu
      exact hq (hp ⟨j,hj,rfl⟩)
    intro w
    rw [hw,hc,mul_add,add_comm]

theorem block_program (h : ∀ i ∈ S, (B i).Nonempty)
    (hd : (S : Set ι).PairwiseDisjoint B) (hu : S.biUnion B = univ) :
    ∃ p : Program signature n (4*(n-S.card)), blocks S B ⊆ available interpretation p ∧
      ∀ w, p.cost w = pairPrice w * (n-S.card) := by
  obtain ⟨k,p,hp,hk,hc⟩ := block_plan h
  have he : (∑ i ∈ S, ((B i).card-1)) = n-S.card := by
    rw [sum_tsub_distrib S (fun i hi => card_pos.mpr (h i hi)),
      ← card_biUnion hd,hu,card_univ,Fintype.card_fin]
    simp
  rw [he] at hk hc
  subst k
  exact ⟨p,hp,hc⟩

theorem block_readout (hd : (S : Set ι).PairwiseDisjoint B)
    (hu : S.biUnion B = univ) :
    readout S (fun i => parityOn (B i)) = parity n := by
  funext x
  rw [readout,← parityOn_biUnion hd,hu]
  rfl

theorem direct_sum (hs : S.Nonempty) (h : ∀ i ∈ S, (B i).Nonempty)
    (hd : (S : Set ι).PairwiseDisjoint B) (hu : S.biUnion B = univ) :
    poolCost (blocks S B) = 4*(n-S.card) := by
  obtain ⟨p,hp,_⟩ := block_program h hd hu
  exact le_antisymm (poolCost_le p hp)
    (readout_lower hs (block_readout hd hu) (fun i hi => ⟨i,hi,rfl⟩))

def blockCosts (S : Finset ι) (B : ι → Finset (Fin n)) (a b : ℝ) : Set ℝ :=
  {r | ∃ k, ∃ p : Program signature n k, blocks S B ⊆ available interpretation p ∧
    r = a*(p.cost Branch.binary:ℝ) + b*(p.cost notCost:ℝ)}

theorem weighted_direct_sum (hs : S.Nonempty) (h : ∀ i ∈ S, (B i).Nonempty)
    (hd : (S : Set ι).PairwiseDisjoint B) (hu : S.biUnion B = univ)
    {a b : ℝ} (hb : 0 ≤ b) (ha : b ≤ a) :
    IsLeast (blockCosts S B a b) ((3*a+b)*((n-S.card:ℕ):ℝ)) := by
  constructor
  · obtain ⟨p,hp,he⟩ := block_program h hd hu
    refine ⟨_,p,hp,?_⟩
    rw [he,he,show pairPrice Branch.binary = 3 by rfl,show pairPrice notCost = 1 by rfl]
    push_cast
    ring
  rintro _ ⟨_,p,hp,rfl⟩
  exact readout_weighted hs (block_readout hd hu) p
    (fun i hi => hp ⟨i,hi,rfl⟩) hb ha

end QGCT.Gap.Slices.Full
