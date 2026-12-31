module

public import QGCT.Quantum.ArcResilience
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Routing space inside an arbitrary large set of query arcs

Choose ap tails of high degree. If few heads have at least a neighbors
among them, the total edge count is too small. Pigeonholing the remaining
heads by their neighborhoods gives a complete directed rectangle of
side at least a. All its vertices can avoid a prescribed exceptional set.
-/

@[expose] public section

noncomputable section

open Finset Equiv QGCT.BooleanSemantics

namespace QGCT.Quantum.Access

variable {m a p : ℕ}

def overhead (a p : ℕ) : ℕ := a*p + 1 + 2^(a*p)*a + 2*a

def threshold (m a p : ℕ) : ℕ := m*(m/p) + overhead a p*m

private def row (W : Finset (Arc m)) (i : Fin m) := univ.filter fun j => (i,j) ∈ W

private lemma rows_sum (W : Finset (Arc m)) : ∑ i, (row W i).card = W.card := by
  have h : ((univ : Finset (Fin m)) ×ˢ univ).filter (fun z => z ∈ W) = W := by ext; simp
  conv_rhs => rw [← h,card_filter,sum_product]
  simp only [row,card_filter]

private lemma high_rows {W : Finset (Arc m)}
    (hw : m*(m/p) + (a*p + 1 + 2^(a*p)*a)*m < W.card) :
    ∃ T : Finset (Fin m), T.card = a*p ∧
      ∀ i ∈ T, m/p + 1 + 2^(a*p)*a < (row W i).card := by
  let r := m/p + 1 + 2^(a*p)*a
  let H := univ.filter fun i => r < (row W i).card
  have hh : a*p ≤ H.card := by
    by_contra! h
    have he (i : Fin m) : (row W i).card ≤ r + if i ∈ H then m else 0 := by
      by_cases hi : i ∈ H
      · rw [ite_eq_left hi]
        have he : (row W i).card ≤ m := (card_le_univ _).trans_eq (Fintype.card_fin _)
        exact le_add_left he
      · have : (row W i).card ≤ r := not_lt.mp (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))
        exact le_add_right this
    have ht := sum_le_sum (s := univ) (fun i _ => he i)
    rw [rows_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
      ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul] at ht
    unfold r at ht
    linarith only [ht,hw,Nat.mul_le_mul_right m h.le]
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq hh
  exact ⟨T,hc,fun i hi => (mem_filter.mp (hT hi)).2⟩

private lemma common {W : Finset (Arc m)} (hp : 1 ≤ p) (ha : 1 ≤ a)
    (hw : m*(m/p) + (a*p + 1 + 2^(a*p)*a)*m < W.card) :
    ∃ U V : Finset (Fin m), a ≤ U.card ∧ a ≤ V.card ∧ ∀ i ∈ U, ∀ j ∈ V, (i,j) ∈ W := by
  obtain ⟨T,hT,hr⟩ := high_rows hw
  let col (j : Fin m) := T.filter fun i => (i,j) ∈ W
  let Q := univ.filter fun j => a ≤ (col j).card
  have hsum : ∑ i ∈ T, (row W i).card = ∑ j, (col j).card := by
    simp only [row,col,card_filter]
    rw [sum_comm]
  have hq : 2^(a*p)*a < Q.card := by
    by_contra! h
    have he (j : Fin m) : (col j).card ≤ a + if j ∈ Q then T.card else 0 := by
      by_cases hj : j ∈ Q
      · rw [ite_eq_left hj]
        exact le_add_left (card_filter_le _ _)
      · have : (col j).card < a := not_le.mp (fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩))
        omega
    have ht := sum_le_sum (s := univ) (fun j _ => he j)
    rw [← hsum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
      ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,hT] at ht
    have hb := sum_lt_sum_of_nonempty (card_pos.mp (show 0 < T.card by
      rw [hT];exact Nat.mul_pos ha hp)) hr
    rw [sum_const,smul_eq_mul,hT] at hb
    linarith only [ht,hb,Nat.mul_le_mul_left a (Nat.lt_mul_div_succ m hp).le,
      Nat.mul_le_mul_right (a*p) h]
  have hmap (j) (_ : j ∈ Q) : col j ∈ T.powerset := mem_powerset.mpr (filter_subset _ _)
  obtain ⟨U,_,hu⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap
    (show T.powerset.card*a < Q.card by rw [card_powerset,hT]; exact hq)
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.zero_lt_of_lt hu)
  have hU := (mem_filter.mp (mem_filter.mp hj).1).2
  rw [(mem_filter.mp hj).2] at hU
  refine ⟨U,_,hU,hu.le,fun i hi l hl => ?_⟩
  rw [← (mem_filter.mp hl).2] at hi
  exact (mem_filter.mp hi).2

theorem patch {L : Finset (Fin (m*m))} {X : Finset (Fin m)}
    (ha : 1 ≤ a) (hp : 1 ≤ p) (hx : X.card ≤ a) (hl : L ⊆ arcInputs m)
    (hc : threshold m a p < L.card) :
    ∃ U V : Finset (Fin m), a ≤ U.card ∧ a ≤ V.card ∧ Disjoint U X ∧ Disjoint V X ∧
      Disjoint U V ∧ ∀ i ∈ U, ∀ j ∈ V, finProdFinEquiv (i,j) ∈ L := by
  let Z := (X ×ˢ univ) ∪ (univ ×ˢ X)
  let W := (L.image finProdFinEquiv.symm) \ Z
  have hz : Z.card ≤ 2*a*m := by
    apply (card_union_le _ _).trans
    rw [card_product,card_product,card_univ,Fintype.card_fin]
    linarith only [Nat.mul_le_mul_right m hx]
  have hw : m*(m/p) + (a*p + 1 + 2^(a*p)*a)*m < W.card := by
    have h := le_card_sdiff Z (L.image finProdFinEquiv.symm)
    rw [card_image_of_injective _ finProdFinEquiv.symm.injective] at h
    unfold threshold overhead at hc
    rw [Nat.add_mul] at hc
    unfold W
    omega
  obtain ⟨U,V,hu,hv,h⟩ := common hp ha hw
  have he (i) (hi : i ∈ U) (j) (hj : j ∈ V) :
      i ∉ X ∧ j ∉ X ∧ i ≠ j ∧ finProdFinEquiv (i,j) ∈ L := by
    obtain ⟨hm,hz'⟩ := mem_sdiff.mp (h i hi j hj)
    have hL : finProdFinEquiv (i,j) ∈ L := by
      obtain ⟨k,hk,he⟩ := mem_image.mp hm
      rw [← he,Equiv.apply_symm_apply]
      exact hk
    obtain ⟨z,hz',hz''⟩ := mem_image.mp (hl hL)
    have hd := (mem_activeArcs.mp hz').1
    rw [finProdFinEquiv.injective hz''] at hd
    exact ⟨fun hp => (mem_sdiff.mp (h i hi j hj)).2
      (mem_union_left _ (mem_product.mpr ⟨hp,mem_univ _⟩)),
      fun hp => (mem_sdiff.mp (h i hi j hj)).2
        (mem_union_right _ (mem_product.mpr ⟨mem_univ _,hp⟩)),hd,hL⟩
  obtain ⟨u,hu'⟩ := card_pos.mp (ha.trans hu)
  obtain ⟨v,hv'⟩ := card_pos.mp (ha.trans hv)
  exact ⟨U,V,hu,hv,disjoint_left.mpr (fun i hi => (he i hi v hv').1),
    disjoint_left.mpr (fun j hj => (he u hu' j hj).2.1),
    disjoint_left.mpr (fun i hi hj => (he i hi i hj).2.2.1 rfl),fun i hi j hj =>
      (he i hi j hj).2.2.2⟩

end QGCT.Quantum.Access
