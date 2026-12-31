module

public import QGCT.LinearRank.Gates

/-!
# Fractional covers and conditional rank

The weighted form of Shearer's inequality holds for any polymatroid.
Applying it to a contraction and then pulling back along an index map
allows repeated variables and arbitrary side information.
-/

@[expose] public section

noncomputable section

namespace QGCT.LinearRank

open scoped Classical BigOperators
open Finset

variable {α ι Ω : Type*}

namespace Rank

/-- Weighted Shearer inequality, including fractional covers. -/
theorem shearer (p : Rank α) [Fintype ι] (A : ι → Set α) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (c : ℝ) (S : Set α) (hs : S.Finite)
    (hcov : ∀ x ∈ S, c ≤ ∑ i, if x ∈ A i then w i else 0) :
    c * p.value S ≤ ∑ i, w i * p.value (S ∩ A i) := by
  induction S, hs using Set.Finite.induction_on with
  | empty => simp [p.empty]
  | @insert x S hx hs ih =>
    have h := ih fun a ha => hcov a (Set.mem_insert_of_mem _ ha)
    have hc := mul_le_mul_of_nonneg_right (hcov x (Set.mem_insert _ _)) (p.gain_nonneg {x} S)
    rw [Finset.sum_mul] at hc
    have hu : p.value (insert x S) = p.value S + p.gain {x} S := by
      rw [gain, Set.singleton_union]
      ring
    rw [hu, mul_add]
    apply (add_le_add h hc).trans
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases hxi : x ∈ A i
    · rw [ite_eq_left hxi, Set.insert_inter_of_mem hxi, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hw i)
      have hm := p.gain_anti {x} (show S ∩ A i ⊆ S from Set.inter_subset_left)
      change p.gain {x} S ≤ p.value ({x} ∪ (S ∩ A i)) - p.value (S ∩ A i) at hm
      rw [Set.singleton_union] at hm
      linarith
    · rw [ite_eq_right hxi, Set.insert_inter_of_notMem hxi, zero_mul, add_zero]

theorem shearer_uniform (p : Rank α) [Fintype ι] [Finite α] (A : ι → Set α) (c : ℝ)
    (hcov : ∀ x, c ≤ ∑ i, if x ∈ A i then (1 : ℝ) else 0) :
    c * p.value Set.univ ≤ ∑ i, p.value (A i) := by
  simpa only [Set.univ_inter, one_mul] using
    p.shearer A (fun _ => 1) (fun _ => zero_le_one) c Set.univ (Set.finite_univ)
      (fun x _ => hcov x)

/-- Cost of generating a tuple, allowing a uniform upper bound for each entry. -/
theorem gain_image (p : Rank α) (S : Set α) (f : ι → α) (D : Finset ι)
    {b : ℝ} (h : ∀ i ∈ D, p.gain {f i} S ≤ b) :
    p.gain (f '' ↑D) S ≤ D.card * b := by
  induction D using Finset.induction_on with
  | empty => simp [gain]
  | @insert i D hi ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, ← Set.singleton_union,
      Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    apply (p.gain_subadd _ _ _).trans
    linarith [h i (Finset.mem_insert_self _ _), ih (fun x hx => h x (Finset.mem_insert_of_mem hx))]

end Rank

def disjunction (D : Finset ι) (f : ι → Table Ω) : Table Ω :=
  fun x => decide (∃ i ∈ D, f i x = true)

theorem disjunction_insert (D : Finset ι) (f : ι → Table Ω) (i : ι) :
    disjunction (insert i D) f = join (f i) (disjunction D f) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [disjunction, join]

theorem GateBound.disjunction_le {p : Rank (Table Ω)} {b : ℝ} (g : GateBound p b)
    (S : Tables Ω) (D : Finset ι) (f : ι → Table Ω) (hn : D.Nonempty)
    (h : ∀ i ∈ D, f i ∈ S) :
    p.gain {disjunction D f} S ≤ (D.card - 1 : ℝ) * b := by
  induction hn using Finset.Nonempty.cons_induction with
  | singleton i =>
    have he : disjunction {i} f = f i := by funext x; simp [disjunction]
    rw [he, p.gain_zero (Set.singleton_subset_iff.mpr (h i (Finset.mem_singleton_self _)))]
    simp
  | cons i D hi hn ih =>
    rw [Finset.cons_eq_insert] at h ⊢
    rw [disjunction_insert, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    apply (g.join_le _ _ _).trans
    rw [p.gain_zero (Set.singleton_subset_iff.mpr (h i (Finset.mem_insert_self _ _)))]
    linarith [ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]

end QGCT.LinearRank
