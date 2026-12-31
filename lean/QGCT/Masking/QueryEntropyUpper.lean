module

public import QGCT.Masking.QueryEntropyLower

/-!
# Matching rank and query upper bound over the whole counting range

On the smaller budgets take independent choices from blocks of
addresses. Near the full truth table use the complement symmetry of
the truncated parity basis on an arbitrary subset of coordinates.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.Entropy

open Interpolation (bits)
open Witness

variable {n s q j d c B : ℕ} {F : Finset (BooleanFunction n)}

theorem short_masks (h : j < 2^n) (hq : j ≤ 2*q) : 2^j ≤ #(masks n q) := by
  obtain ⟨S,_,he⟩ := exists_subset_card_eq (s := (univ : Finset (BitString n)))
    (show j+1 ≤ _ by simpa [rows] using h)
  let small := S.powerset.filter (fun U => #U ≤ q)
  let big := S.powerset.filter (fun U => ¬ #U ≤ q)
  have hc : #small + #big = 2^(j+1) := by
    rw [show #small + #big = _ from card_filter_add_card_filter_not (fun U => #U ≤ q),
      card_powerset,he]
  have hl : #small ≤ #(masks n q) := by
    refine card_le_card fun U hU => mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
    exact (mem_filter.mp hU).2
  have hu : #big ≤ #small := by
    apply card_le_card_of_injOn (fun U => S \ U)
    · intro U hU
      obtain ⟨ht,hv⟩ := mem_filter.mp hU
      refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,?_⟩
      rw [card_sdiff_of_subset (mem_powerset.mp ht)]
      omega
    intro U hU V hV hUV
    have h₁ := mem_powerset.mp (mem_filter.mp hU).1
    have h₂ := mem_powerset.mp (mem_filter.mp hV).1
    exact (Finset.sdiff_sdiff_eq_self h₁).symm.trans
      ((congrArg (S \ ·) hUV).trans (Finset.sdiff_sdiff_eq_self h₂))
  rw [pow_succ] at hc
  omega

theorem all_masks (h : 2^n ≤ q) : #(masks n q) = 2^(2^n) := by
  rw [masks,filter_eq_self.mpr (fun S hS => ?_),card_powerset,card_univ,rows]
  simpa only [card_univ,rows] using (card_le_card (mem_powerset.mp hS)).trans
    (by simpa only [card_univ,rows] using h)

theorem count_masks (hd : d + Nat.log 2 B = n+1)
    (hc : c ≤ B) (hu : B+c ≤ 2^n) (hq : 4*B ≤ d*q) :
    2^(B+c) ≤ #(masks n q) := by
  by_cases h : 4 ≤ d
  · let b := d-2
    have hb : 2^b * B ≤ 2^n := by
      apply (Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) B).le).trans
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold b; omega)
    have hq' : B+c ≤ b * min q B := by
      have hl : 2 ≤ b := by unfold b; omega
      have ht : d ≤ 2*b := by unfold b; omega
      rcases le_total q B with hv|hv
      · rw [min_eq_left hv]
        linarith only [hc,hq,Nat.mul_le_mul_right q ht]
      rw [min_eq_right hv]
      exact (by linarith only [hc,Nat.mul_le_mul_right B hl])
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) hq').trans
    apply (Table.masks_lower ((Nat.mul_le_mul_left _ (min_le_right q B)).trans hb)).trans
    refine card_le_card fun U hU => mem_filter.mpr ⟨mem_univ _,?_⟩
    exact (mem_filter.mp hU).2.trans (min_le_left ..)
  rcases eq_or_lt_of_le hu with he|he
  · have hl : d ≤ 2 := by
      by_contra! hh
      have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) B
      have hf := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show Nat.log 2 B+1+1 ≤ n by omega)
      rw [pow_succ] at hf
      omega
    have hn : 2^n ≤ q := by linarith only [he,hc,hq,Nat.mul_le_mul_right q hl]
    rw [all_masks hn,he]
  exact short_masks he (by linarith only [hc,hq,Nat.mul_le_mul_right q (show d ≤ 4 by omega)])

theorem upper (hn : 16 ≤ n) (hs : n+1 ≤ s) (hc : c ≤ bits n s)
    (hu : bits n s+c ≤ 2^n) (hq : 4*bits n s ≤ gap n s*q)
    (hF : #(cloud F) ≤ 2^bits n s) :
    2^c * (matrix F q).rank ≤ #(masks n q) := by
  obtain ⟨_,_,he,_⟩ := bounds hn hs ((Nat.le_add_right ..).trans hu)
  have hm : (matrix F q).rank ≤ #(cloud F) := by
    rw [matrix_rank]
    exact (finrank_range_le_card (R := ℂ) (fun f : cloud F => column q f.val)).trans_eq
      (Fintype.card_coe _)
  apply (Nat.mul_le_mul_left _ (hm.trans hF)).trans
  rw [mul_comm,← pow_add]
  exact count_masks he.symm hc hu hq

end Coherent.Entropy

end QGCT.Masking
