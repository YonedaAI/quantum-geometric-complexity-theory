module

public import QGCT.Quantum.PivotOwners

/-!
# Three colors for a fixed system of assignments

The undirected conflict graph has maximum degree three. In every
nonempty induced subgraph the earliest pivot has degree at most two.
Consequently the triples admit a proper three-coloring. Each triple
has at most one neighbor in at least one of the other colors.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum.Triples

variable {n : ℕ} {C : Circuit signature n 1} {D : Finset (Fin n)}

structure Layout (C : Circuit signature n 1) (D : Finset (Fin n)) where
  pick : ∀ i : ↥D, Assigned C i.val

namespace Layout

variable (A : Layout C D) {i j : ↥D}

def neighbors (i : ↥D) : Finset ↥D :=
  univ.filter fun j => j ≠ i ∧ ¬Disjoint (A.pick i).set (A.pick j).set

lemma mem_neighbors : j ∈ A.neighbors i ↔
    j ≠ i ∧ ¬Disjoint (A.pick i).set (A.pick j).set := by simp [neighbors]

lemma neighbor_symm (h : j ∈ A.neighbors i) : i ∈ A.neighbors j := by
  obtain ⟨hne,h⟩ := A.mem_neighbors.mp h
  exact A.mem_neighbors.mpr ⟨Ne.symm hne,fun hd => h hd.symm⟩

theorem degree (i : ↥D) : (A.neighbors i).card ≤ 3 := by
  let T := A.pick i
  let R := Assigned.rivals (C := C) (i := i.val)
  have hs : (A.neighbors i).image Subtype.val ⊆ T.set.biUnion R := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨hne,h⟩ := A.mem_neighbors.mp hj
    obtain ⟨g,hg,hg'⟩ := not_disjoint_iff.mp h
    exact mem_biUnion.mpr ⟨g,hg,Assigned.mem_rivals.mpr
      ⟨fun he => hne (Subtype.ext he),(A.pick j).owned hg'⟩⟩
  have hh := sum_le_card_nsmul T.set (fun g => (R g).card) 1 (fun _ hg => T.single_rival hg)
  rw [smul_eq_mul,mul_one,T.triple.1] at hh
  rw [← card_image_of_injective _ Subtype.val_injective]
  exact (card_le_card hs).trans (card_biUnion_le.trans hh)

lemma earliest (S : Finset ↥D) (hs : S.Nonempty) :
    ∃ i ∈ S, (A.neighbors i ∩ S).card ≤ 2 := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image S (fun i => (A.pick i).gate) hs
  let T := A.pick i
  have ht : (A.neighbors i ∩ S).image Subtype.val ⊆ T.conflicts.erase i.val := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨hn,hS⟩ := mem_inter.mp hj
    obtain ⟨hne,h⟩ := A.mem_neighbors.mp hn
    obtain ⟨g,hg,hg'⟩ := not_disjoint_iff.mp h
    exact mem_erase.mpr ⟨fun he => hne (Subtype.ext he),T.collide (A.pick j) (hmin _ hS) hg hg'⟩
  refine ⟨i,hi,?_⟩
  rw [← card_image_of_injective _ Subtype.val_injective]
  apply (card_le_card ht).trans
  have hm : i.val ∈ T.conflicts := mem_insert_self _ _
  rw [card_erase_of_mem hm]
  have := T.conflicts_card
  omega

theorem coloring (S : Finset ↥D) :
    ∃ c : ↥D → Fin 3, ∀ i ∈ S, ∀ j ∈ S, j ∈ A.neighbors i → c i ≠ c j := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hs]
      exact ⟨fun _ => 0,by simp⟩
    obtain ⟨i,hi,hsmall⟩ := A.earliest S hs
    obtain ⟨c,hc⟩ := ih (S.erase i) (erase_ssubset hi)
    have hlt : ((A.neighbors i ∩ S).image c).card < (univ : Finset (Fin 3)).card :=
      (card_image_le.trans hsmall).trans_lt (by simp)
    obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card hlt
    have havoid (j) (hj : j ∈ S) (hn : j ∈ A.neighbors i) : b ≠ c j :=
      fun he => hb (he.symm ▸ mem_image_of_mem c (mem_inter.mpr ⟨hn,hj⟩))
    refine ⟨Function.update c i b,fun v hv w hw hn => ?_⟩
    have hne := (A.mem_neighbors.mp hn).1
    by_cases hv' : v = i
    · subst v
      rw [Function.update_self,Function.update_of_ne hne]
      exact havoid _ hw hn
    by_cases hw' : w = i
    · subst w
      rw [Function.update_self,Function.update_of_ne hv']
      exact (havoid _ hv (A.neighbor_symm hn)).symm
    rw [Function.update_of_ne hv',Function.update_of_ne hw']
    exact hc v (mem_erase.mpr ⟨hv',hv⟩) w (mem_erase.mpr ⟨hw',hw⟩) hn

lemma sparse_color (c : ↥D → Fin 3) (i : ↥D) :
    ∃ b, b ≠ c i ∧ ((A.neighbors i).filter fun j => c j = b).card ≤ 1 := by
  let S := (univ : Finset (Fin 3)).erase (c i)
  let q (b : Fin 3) := ((A.neighbors i).filter fun j => c j = b).card
  have ht : ∑ b, q b = (A.neighbors i).card := by
    simpa [q] using sum_fiberwise (A.neighbors i) c (fun _ => 1 : ↥D → ℕ)
  have hs : ∑ b ∈ S, q b ≤ 3 := (sum_le_sum_of_subset (subset_univ _)).trans
    (ht.le.trans (A.degree i))
  by_contra! h
  have h' : ∑ _ ∈ S, 2 ≤ ∑ b ∈ S, q b :=
    sum_le_sum fun b hb => h b (mem_erase.mp hb).1
  simp [S] at h'
  unfold S at hs
  omega

end Layout
end QGCT.Quantum.Triples
