module

public import QGCT.Gap.Neighborhood

/-!
# A deterministic bound for vertex cover

Remove the closed neighborhood of a minimum-degree vertex and add its
neighbors to a cover of the remaining graph. For a vertex with k
neighbors, the slack in the bound is at least (k − 3)².
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {G : Graph n} {V W S T : Finset (Fin n)}

theorem Touches.glue (ha : Touches (away G W) S) (hb : Touches (near G W) T) :
    Touches G (S ∪ T) := by
  intro D hd
  by_cases h : Disjoint D.val W
  · obtain ⟨i,hi,hs⟩ := ha D (mem_filter.mpr ⟨hd,h⟩)
    exact ⟨i,hi,mem_union_left _ hs⟩
  obtain ⟨i,hi,ht⟩ := hb D (mem_filter.mpr ⟨hd,h⟩)
  exact ⟨i,hi,mem_union_right _ ht⟩

theorem square_bound (k : ℕ) : 16*k ≤ 9*(k+1)+k*(k+1) := by
  have h : (16 : ℤ)*k ≤ 9*(k+1)+k*(k+1) := by nlinarith [sq_nonneg ((k:ℤ)-3)]
  exact_mod_cast h

theorem greedy (h : Supported G V) :
    ∃ C, Touches G C ∧ 16 * C.card ≤ 9 * V.card + 2 * G.card := by
  induction V using Finset.strongInductionOn generalizing G with
  | _ V ih =>
    by_cases hv : V.Nonempty
    · obtain ⟨i,hi,hm⟩ := exists_min_image V (degree G) hv
      let W := closed G i
      have hs : W ⊆ V := h.closed hi
      have hw : W.Nonempty := ⟨i,mem_insert_self _ _⟩
      obtain ⟨S,ha,hb⟩ := ih _ (sdiff_ssubset hs hw) (h.away W)
      refine ⟨_,ha.glue (neighbors_touch G i),?_⟩
      have h₀ := square_bound (neighbors G i).card
      have h₁ := closed_edges h hi hm
      have h₂ := away_near G W
      have h₃ := card_sdiff_add_card_eq_card hs
      have h₄ := card_union_le S (neighbors G i)
      have h₅ : W.card = (neighbors G i).card + 1 := closed_card G i
      unfold W at *
      omega
    refine ⟨∅,fun D hd => ?_,by simp⟩
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < D.val.card by rw [D.property]; decide)
    exact (hv ⟨i,h D hd hi⟩).elim

theorem Touches.vertex (h : Touches G V) :
    VertexCover G 1 (fun i => if i ∈ V then 1 else 0) := by
  intro D hd
  obtain ⟨i,hi,hv⟩ := h D hd
  rw [sum_boole,Nat.cast_id]
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hv⟩⟩

theorem Touches.upper (h : Touches G V) : integerCost (triples G) 1 ≤ V.card := by
  simpa [sum_ite_mem] using h.vertex.upper

theorem greedy_bound (h : Supported G V) :
    16 * integerCost (triples G) 1 ≤ 9 * V.card + 2 * G.card := by
  obtain ⟨_,hc,hu⟩ := greedy h
  exact (Nat.mul_le_mul_left _ hc.upper).trans hu

end QGCT.Gap.Cover
