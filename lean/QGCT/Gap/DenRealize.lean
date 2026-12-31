module

public import QGCT.Gap.DenShares

/-!
# Achieving the packing bound exactly at dyadic multiples

The side shares cover every additional triangle. Any tight
cover has the prescribed initial arm and exact successive
halvings, so no other demand can achieve this bound.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Chain

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {A F G : Family n} {T : Triple n} {D : Pair n} {w : Triple n → ℕ}



variable {v : Pairs (Size k)}

namespace Realizes

variable (h : Realizes v)
include h

theorem start_ok : 2^k ≤ (start k).load v := by
  have he := h.primary (0,true)
  simp only [start,Face.load]
  simp only [portion,ite_true,share_start,amount] at he
  omega

theorem upper_ok (r : Fin k) : 2^k ≤ (upper r).load v := by
  rw [high_sum,← weight_sum r]
  exact Nat.add_le_add (Nat.add_le_add (h.upper_side (r,0)).1 (h.upper_side (r,1)).1)
    (h.upper_side (r,2)).1

theorem lower_first (p : Cell k) : 2^k ≤ (lowerFirst p).load v := by
  have hl : weight p ≤ num v (lo p) (arm (opposite (rail p))) := (h.lower_link p).2.1
  have hu := h.primary (opposite (rail p))
  have he := portion_sum (rail p)
  simp only [lowerFirst,Face.load]
  rw [num_symm v (arm _) (hub k)]
  unfold weight at hl
  unfold amount at hu
  omega

theorem lower_last (p : Cell k) : 2^k ≤ (lowerLast p).load v := by
  have hl : 2^k - weight p ≤ num v (lo p) (ltap p) := (h.lower_link p).1
  have hu := h.main_side p
  simp only [lowerLast,Face.load]
  unfold lowSide at hu
  omega

theorem upper_first (p : Cell k) : 2^k ≤ (upperFirst p).load v := by
  have hl : 2^k - weight p ≤ num v (hi p) (arm (rail p)) := (h.upper_link p).2.1
  have hu := h.primary (rail p)
  simp only [upperFirst,Face.load]
  rw [num_symm v (arm _) (hub k)]
  unfold weight at hl
  unfold amount at hu
  omega

theorem upper_last (p : Cell k) : 2^k ≤ (upperLast p).load v := by
  have hl : 2^k - weight p ≤ num v (hi p) (htip p) := (h.upper_side p).2.1
  have hu : weight p ≤ num v (hi p) (htap p) := (h.upper_link p).1
  simp only [upperLast,Face.load]
  omega

theorem extra_ok (i : Extra k) : 2^k ≤ (extra i).load v := by
  rcases i with a | r | ⟨p,j⟩
  · exact h.start_ok
  · exact h.upper_ok r
  fin_cases j
  · exact h.lower_first p
  · exact h.lower_last p
  · exact h.upper_first p
  exact h.upper_last p

theorem cover : Covers (requests k) (2^k) v := by
  intro T ht
  rcases mem_union.mp ht with ht | ht
  · obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    rw [Face.count]
    exact (quota_total i).symm.le.trans (h i).lower
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  rw [Face.count]
  exact h.extra_ok i

end Realizes

theorem full (k : ℕ) : ∃ v : Pairs (Size k), Tight (2^k) v := by
  obtain ⟨u,hu,h⟩ := deliver (anchor (k:=k)) quota quota_total
  exact ⟨u,(Realizes.cover h),hu.le⟩

theorem exact_cover (k N : ℕ) :
    (∃ v : Pairs (Size k), Tight N v) ↔ 2^k ∣ N := by
  constructor
  · rintro ⟨v,hv⟩
    exact hv.divides
  rintro ⟨d,rfl⟩
  obtain ⟨v,h⟩ := full k
  refine ⟨d • v,fun T ht => ?_,?_⟩
  · rw [multiplicity_many,Nat.mul_comm (2^k)]
    exact Nat.mul_le_mul_left d (h.covers T ht)
  rw [Multiset.card_nsmul,Nat.mul_comm (2^k),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h.bound

end QGCT.Gap.Cover.Separate.Chain
