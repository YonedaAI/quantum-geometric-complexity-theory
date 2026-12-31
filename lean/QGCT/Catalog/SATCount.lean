module

public import QGCT.Catalog.SATSchedule
public import CslibFrontier.Foundations.Data.List.ListsUpTo

/-!
# Counting distinct transcripts with a short hint

If a hint of r bits and a word together distinguish at least 2^h
objects, the mean word cost is at least h−r−1 bits. Summing the
number of short words over all thresholds loses only one bit, even
for a large alphabet. The spare alphabet symbol pays for the length.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open Finset
open Cslib.ForMathlib.List (listsUpTo mem_listsUpTo length_listsUpTo_le)

variable {α β : Type*} [Fintype β] {r h : ℕ} {S : Finset α}
  {u : α → BitString r} {w : α → List β}

theorem short_count (hb : Fintype.card β < 2^b) (hb' : 0 < b)
    (hi : Set.InjOn (fun i => (u i,w i)) S) (j : ℕ) :
    (S.filter fun i => b * (w i).length ≤ j).card ≤ 2^r * 2^j := by
  let l := (univ : Finset β).toList
  let W := listsUpTo l (j / b)
  have hc : W.toFinset.card ≤ 2^j := by
    refine (List.toFinset_card_le _).trans ((length_listsUpTo_le l _).trans ?_)
    have hu : l.length + 1 ≤ 2^b := by simpa [l] using hb
    refine (Nat.pow_le_pow_left hu _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)
  have hsize : (univ : Finset (BitString r)).card = 2^r := by
    simp [BitString]
  rw [← hsize]
  refine le_trans (b := ((univ : Finset (BitString r)) ×ˢ W.toFinset).card) ?_
    (by rw [card_product]; exact Nat.mul_le_mul_left _ hc)
  apply card_le_card_of_injOn (fun i => (u i,w i))
  · intro i he
    refine mem_product.mpr ⟨mem_univ _,List.mem_toFinset.mpr (mem_listsUpTo.mpr ⟨?_,?_⟩)⟩
    · rw [Nat.le_div_iff_mul_le hb',Nat.mul_comm]
      exact (mem_filter.mp he).2
    exact fun _ _ => by simp [l]
  exact hi.mono (fun _ he => (mem_filter.mp he).1)

theorem deficit (hb : Fintype.card β < 2^b) (hb' : 0 < b)
    (hi : Set.InjOn (fun i => (u i,w i)) S) (j : ℕ) :
    (∑ i ∈ S, (j - b * (w i).length)) + 2^r ≤ 2^r * 2^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have eq (v : ℕ) : j+1-v = (j-v) + if v ≤ j then 1 else 0 := by
      split <;> omega
    simp_rw [eq]
    rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,Nat.mul_one,pow_succ,← Nat.mul_assoc]
    have hh := short_count hb hb' hi j
    omega

theorem total_length (hb : Fintype.card β < 2^b) (hb' : 0 < b)
    (hi : Set.InjOn (fun i => (u i,w i)) S) (hs : 2^h ≤ S.card) :
    S.card * (h-r-1) ≤ b * ∑ i ∈ S, (w i).length := by
  by_cases hr : r ≤ h
  · have hh := deficit hb hb' hi (h-r)
    rw [← pow_add,Nat.add_sub_of_le hr] at hh
    have he : S.card * (h-r) ≤ (∑ i ∈ S, (h-r-b*(w i).length)) + b * ∑ i ∈ S, (w i).length := by
      rw [mul_sum,← sum_add_distrib,← smul_eq_mul,← sum_const]
      exact sum_le_sum (fun _ _ => by omega)
    rw [Nat.mul_sub_left_distrib,Nat.mul_one,Nat.sub_le_iff_le_add,Nat.add_comm]
    exact he.trans (Nat.add_le_add_right
      (((Nat.le_add_right _ _).trans hh).trans hs) _)
  simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hr)]

end QGCT.Catalog.Split
