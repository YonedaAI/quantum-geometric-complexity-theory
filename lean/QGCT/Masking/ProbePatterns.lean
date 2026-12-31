module

public import QGCT.Masking.ProbeDensity

/-!
# Discrepant row patterns for two finite tables

Group rows by their normalized binary pattern and subtract the two
multiplicities. If any discrepancy remains, there are at least two and
at most twice the number of rows. The total discrepancy is zero.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Positions.Stencil

variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]

def count (R : I → X → Bool) (r : X → Bool) : ℤ := #{i | R i = r}

def gap (R T : I → X → Bool) (r : X → Bool) : ℤ := count R r - count T r

def discrepancies (R T : I → X → Bool) := univ.filter fun r => gap R T r ≠ 0

theorem grouped (R : I → X → Bool) (p : (X → Bool) → ℤ) :
    ∑ i, p (R i) = ∑ r, count R r * p r := by
  rw [← sum_fiberwise' univ R p]
  simp [count]

theorem difference_sum (R T : I → X → Bool) (p : (X → Bool) → ℤ) :
    ∑ i, p (R i) - ∑ i, p (T i) =
      ∑ r ∈ discrepancies R T, gap R T r * p r := by
  rw [grouped,grouped,← sum_sub_distrib,discrepancies,sum_filter]
  apply sum_congr rfl
  intro r _
  split
  · exact (sub_mul _ _ _).symm
  rename_i hn
  simp only [not_not,gap,sub_eq_zero] at hn
  simp [hn]

theorem discrepancy_subset (R T : I → X → Bool) :
    discrepancies R T ⊆ univ.image R ∪ univ.image T := by
  intro r hr
  by_contra hn
  simp only [mem_union,mem_image,mem_univ,true_and,not_or,not_exists] at hn
  exact (mem_filter.mp hr).2 (by simp [gap,count,hn.1,hn.2])

theorem discrepancy_card (R T : I → X → Bool) :
    (discrepancies R T).card ≤ 2 * Fintype.card I := by
  apply (card_le_card (discrepancy_subset R T)).trans
  rw [two_mul,← card_univ]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem discrepancy_lower {R T : I → X → Bool} (hs : (discrepancies R T).Nonempty) :
    1 < (discrepancies R T).card := by
  by_contra! he
  obtain ⟨r,hr⟩ := hs
  have hh := difference_sum R T (fun _ => 1)
  rw [sum_eq_single_of_mem r hr (fun s hs hn => (hn (card_le_one.mp he s hs r hr)).elim)] at hh
  exact (mem_filter.mp hr).2 (by simpa using hh.symm)

theorem pattern_density {R T : I → X → Bool} {k t : ℕ} (hi : 2*Fintype.card I ≤ 2^k)
    (a : X) (hr : ∀ i, R i a = false) (ht : ∀ i, T i a = false)
    (hs : (discrepancies R T).Nonempty) (hk : k ≤ t) :
    Fintype.card (X → Fin 5) ≤ 5^(k+1) * #{w : X → Fin 5 |
      (∑ i, power t (dot (integer w) (R i))) ≠ ∑ i, power t (dot (integer w) (T i))} := by
  have ha (r : X → Bool) (h : r ∈ discrepancies R T) : r a = false := by
    rcases mem_union.mp (discrepancy_subset R T h) with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact hr _
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ht _
  have he := density (discrepancy_lower hs) ((discrepancy_card R T).trans hi) a ha
    (gap R T) (fun _ h => (mem_filter.mp h).2) hk
  apply he.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro w hw
  obtain ⟨hu,hh⟩ := mem_filter.mp hw
  refine mem_filter.mpr ⟨hu,fun h => hh ?_⟩
  exact (difference_sum R T (fun r => power t (dot (integer w) r))).symm.trans (sub_eq_zero.mpr h)

end Positions.Stencil

end QGCT.Masking
