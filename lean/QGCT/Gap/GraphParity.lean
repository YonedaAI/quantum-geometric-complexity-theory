module

public import QGCT.Gap.Graph

/-!
# Two-copy optimality for every graph

An (N+2)-fold vertex cover splits into an N-fold and a two-fold cover
at no loss. Give the two-fold cover zero at zero weights, two at weights
at least N+2, and one elsewhere. An edge with an endpoint of weight at
least N+2 is covered there alone, and all remaining edges have two
positive endpoints.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n N : ℕ} {G : Graph n} {a : Fin n → ℕ}

def peel (N x : ℕ) := if x = 0 then 0 else if N+2 ≤ x then 2 else 1

theorem peel_le (N x : ℕ) : peel N x ≤ x := by
  unfold peel
  split_ifs <;> omega

theorem peel_edge {x y : ℕ} (h : N+2 ≤ x+y) :
    2 ≤ peel N x + peel N y ∧ N ≤ x - peel N x + (y - peel N y) := by
  unfold peel
  split_ifs <;> omega

theorem VertexCover.split (h : VertexCover G (N+2) a) :
    ∃ b c, VertexCover G 2 b ∧ VertexCover G N c ∧
      (∑ i, b i) + (∑ i, c i) = ∑ i, a i := by
  let b := fun i => peel N (a i)
  let c := fun i => a i - b i
  have he (D) (hd : D ∈ G) : 2 ≤ (∑ i ∈ D.val, b i) ∧ N ≤ ∑ i ∈ D.val, c i := by
    obtain ⟨i,j,hij,he⟩ := card_eq_two.mp D.property
    have ha := h D hd
    rw [he,sum_pair hij] at ha
    rw [he,sum_pair hij,sum_pair hij]
    exact peel_edge ha
  refine ⟨b,c,fun D hd => (he D hd).1,fun D hd => (he D hd).2,?_⟩
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => Nat.add_sub_of_le (peel_le N (a i))

theorem graph_recurrence (G : Graph n) (N : ℕ) :
    batchCost (edgePool G) (N+2) = batchCost (edgePool G) N + batchCost (edgePool G) 2 := by
  refine le_antisymm (batchCost_subadd _ _ _) ?_
  obtain ⟨a,ha,he⟩ := vertex_attained G (N+2)
  obtain ⟨b,c,hb,hc,hs⟩ := ha.split
  simp only [edgePool,integer_exact,add_mul]
  have hu := hb.upper
  have hv := hc.upper
  omega

theorem graph_even (G : Graph n) (k : ℕ) :
    batchCost (edgePool G) (2*k) = k * batchCost (edgePool G) 2 := by
  induction k with
  | zero =>
    rw [mul_zero,zero_mul]
    exact Nat.eq_zero_of_le_zero ((batchCost_upper (edgePool G) 0).trans (by simp))
  | succ k ih => rw [Nat.mul_succ,graph_recurrence,ih,Nat.succ_mul]

theorem graph_odd (G : Graph n) (k : ℕ) :
    batchCost (edgePool G) (2*k+1) = k * batchCost (edgePool G) 2 + poolCost (edgePool G) := by
  induction k with
  | zero => simp [batchCost_one]
  | succ k ih =>
    rw [Nat.mul_succ,add_right_comm,graph_recurrence,ih,Nat.succ_mul]
    omega

theorem graph_batch (G : Graph n) (N : ℕ) :
    batchCost (edgePool G) N =
      N/2 * batchCost (edgePool G) 2 + N%2 * poolCost (edgePool G) := by
  by_cases h : N%2 = 0
  · rw [h,zero_mul,add_zero,← graph_even,show 2*(N/2) = N by omega]
  · rw [show N%2 = 1 by omega,one_mul,← graph_odd,show 2*(N/2)+1 = N by omega]

theorem graph_two_lower (G : Graph n) (N : ℕ) :
    N * batchCost (edgePool G) 2 ≤ 2 * batchCost (edgePool G) N := by
  have h := batchCost_subadd (edgePool G) N N
  rw [← two_mul,graph_even,← two_mul] at h
  exact h

theorem graph_two_optimal (G : Graph n) :
    (batchCost (edgePool G) 2 : ℝ) = 2 * maximumPrice (edgePool G) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨N,hn,he⟩ := exact_batch (triples G)
    change (batchCost (edgePool G) N : ℝ) = N * maximumPrice (edgePool G) at he
    have hl : (N : ℝ) * batchCost (edgePool G) 2 ≤ 2 * (batchCost (edgePool G) N : ℝ) :=
      by exact_mod_cast graph_two_lower G N
    rw [he,mul_left_comm] at hl
    exact le_of_mul_le_mul_left hl (Nat.cast_pos.mpr hn)
  simpa using ((bounded_overhead (edgePool G)).choose_spec 2).1

theorem graph_excess (G : Graph n) (N : ℕ) :
    (batchCost (edgePool G) N : ℝ) - N * maximumPrice (edgePool G) =
      ((N%2 : ℕ) : ℝ) * ((poolCost (edgePool G) : ℝ) - maximumPrice (edgePool G)) := by
  have he : (N : ℝ) = 2 * ((N/2 : ℕ) : ℝ) + ((N%2 : ℕ) : ℝ) := by
    exact_mod_cast (show N = 2*(N/2) + N%2 by omega)
  rw [graph_batch,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,graph_two_optimal,he]
  ring

end QGCT.Gap.Cover
