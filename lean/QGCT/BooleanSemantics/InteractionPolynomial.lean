module

public import QGCT.BooleanSemantics.Coefficients
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Discrete derivatives and polynomial sparsity

Identifying membership coordinates after taking a discrete derivative cannot
increase the monomial count. On the other hand, any polynomial equal to a
nonzero spike at the origin of a Boolean subcube has a monomial with each
possible support on that subcube.
-/

@[expose] public section

noncomputable section

namespace QGCT.BooleanSemantics

open MvPolynomial Finset
open Cslib.BitString (bitPoint)

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- Identify variables with the same label, withholding coordinate `a`. -/
def pullPool [Fintype ι] (a : ι) (L : ι → ι) (S : Finset ι) : Finset ι :=
  (univ.filter (fun i => L i ∈ S)).erase a

@[simp] theorem mem_pullPool [Fintype ι] {a i : ι} {L : ι → ι} {S : Finset ι} :
    i ∈ pullPool a L S ↔ i ≠ a ∧ L i ∈ S := by
  simp [pullPool]

@[simp] theorem pullPool_empty [Fintype ι] (a : ι) (L : ι → ι) :
    pullPool a L ∅ = ∅ := by
  simp [pullPool]

/-- Take the discrete derivative in coordinate `a`, identify variables
according to `L`, and collapse repeated powers on the Boolean cube. -/
def pullDifference (p : MvPolynomial ι R) (a : ι) (L : ι → ι) : MvPolynomial ι R :=
  ∑ e ∈ p.support with a ∈ e.support,
    monomial (squarefreeExp ((e.support.erase a).image L)) (p.coeff e)

theorem eval_pullDifference [Fintype ι] (p : MvPolynomial ι R)
    (a : ι) (L : ι → ι) (S : Finset ι) :
    eval (bitPoint (bits S)) (pullDifference p a L) =
    eval (bitPoint (bits (insert a (pullPool a L S)))) p -
      eval (bitPoint (bits (pullPool a L S))) p := by
  unfold pullDifference
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, eval_bits_monomial, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  by_cases ha : a ∈ e.support
  · have hno : ¬ e.support ⊆ pullPool a L S := fun h => (mem_pullPool.mp (h ha)).1 rfl
    have he : e.support ⊆ insert a (pullPool a L S) ↔ (e.support.erase a).image L ⊆ S := by
      rw [subset_insert_iff, image_subset_iff]
      exact ⟨fun h _ hi => (mem_pullPool.mp (h hi)).2,
        fun h _ hi => mem_pullPool.mpr ⟨(mem_erase.mp hi).1, h _ hi⟩⟩
    simp only [ha, ite_true, ite_eq_right hno, he, sub_zero, eval_bits_monomial,
      support_squarefreeExp]
  · simp only [ite_eq_right ha, subset_insert_iff, erase_eq_of_notMem ha, sub_self, map_zero]

theorem pullDifference_degree_le (p : MvPolynomial ι R) (a : ι) (L : ι → ι) :
    (pullDifference p a L).totalDegree ≤ p.totalDegree - 1 := by
  apply totalDegree_finsetSum_le
  intro e he
  obtain ⟨hp, ha⟩ := mem_filter.mp he
  apply (isHomogeneous_monomial _ (degree_squarefreeExp _)).totalDegree_le.trans
  apply card_image_le.trans
  rw [card_erase_of_mem ha]
  exact Nat.sub_le_sub_right ((support_card_le_degree e).trans (le_totalDegree hp)) 1

theorem pullDifference_support_le_filter (p : MvPolynomial ι R) (a : ι) (L : ι → ι) :
    (pullDifference p a L).support.card ≤ #{e ∈ p.support | a ∈ e.support} := by
  unfold pullDifference
  apply (card_le_card support_sum).trans
  apply card_biUnion_le.trans
  refine le_trans (sum_le_card_nsmul _ _ 1 fun e _ => ?_) ?_
  · exact (card_le_card support_monomial_subset).trans_eq (card_singleton _)
  · rw [smul_eq_mul, mul_one]

theorem pullDifference_support_le (p : MvPolynomial ι R) (a : ι) (L : ι → ι) :
    (pullDifference p a L).support.card ≤ p.support.card :=
  (pullDifference_support_le_filter p a L).trans (card_filter_le _ _)

variable {p : MvPolynomial ι ℤ} {A : Finset ι} {z : ℤ}

/-- The coefficient of a Boolean spike is its signed value at the origin. -/
theorem spike_coeff (h : ∀ S ⊆ A, eval (bitPoint (bits S)) p = if S = ∅ then z else 0)
    (S : Finset ι) (hS : S ⊆ A) :
    (multilinearize p).coeff (squarefreeExp S) = (-1 : ℤ) ^ S.card * z := by
  induction S using Finset.strongInduction with
  | H S ih =>
    have he : ∑ T ∈ S.powerset, (multilinearize p).coeff (squarefreeExp T) =
        ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card * z := by
      rw [← eval_bits_eq_sum, h S hS, ← sum_mul, sum_powerset_neg_one_pow_card]
      split <;> simp
    have hmem : S ∈ S.powerset := mem_powerset.mpr Subset.rfl
    rw [← sum_erase_add _ _ hmem, ← sum_erase_add _ (fun T => (-1 : ℤ) ^ T.card * z) hmem] at he
    have hrest : ∑ T ∈ S.powerset.erase S, (multilinearize p).coeff (squarefreeExp T) =
        ∑ T ∈ S.powerset.erase S, (-1 : ℤ) ^ T.card * z := by
      apply sum_congr rfl
      intro T ht
      obtain ⟨hne, hm⟩ := mem_erase.mp ht
      have hs := mem_powerset.mp hm
      exact ih T (Finset.ssubset_iff_subset_ne.mpr ⟨hs, hne⟩) (hs.trans hS)
    rw [hrest] at he
    exact add_left_cancel he

/-- A polynomial representing a nonzero spike on the subcube indexed by
`A` needs at least one monomial on every subset of `A`. -/
theorem spike_bounds (hz : z ≠ 0)
    (h : ∀ S ⊆ A, eval (bitPoint (bits S)) p = if S = ∅ then z else 0) :
    A.card ≤ p.totalDegree ∧ 2 ^ A.card ≤ p.support.card := by
  have hsub : A.powerset ⊆ p.support.image Finsupp.support := by
    intro S hS
    have he := spike_coeff h S (mem_powerset.mp hS)
    rw [coeff_multilinearize] at he
    by_contra hm
    have hnone : {e ∈ p.support | e.support = S} = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun e hmem => hm (mem_image.mpr ⟨e, mem_filter.mp hmem⟩)
    rw [hnone, sum_empty] at he
    exact mul_ne_zero (pow_ne_zero _ (by decide)) hz he.symm
  obtain ⟨e, he, heA⟩ := mem_image.mp (hsub (mem_powerset.mpr Subset.rfl))
  constructor
  · rw [← heA]
    exact (support_card_le_degree e).trans (le_totalDegree he)
  · rw [← card_powerset]
    exact (card_le_card hsub).trans card_image_le

/-- A polynomial valued in `{0,…,r-1}` on
every nonempty input, but at least `r` at zero, must have large degree
and support. No extra constant monomial is needed in the product. -/
theorem small_range_bounds {r : ℕ} (hr : 0 < r)
    (hzero : (r : ℤ) ≤ eval (bitPoint (bits ∅)) p)
    (hpos : ∀ S ⊆ A, S.Nonempty → 0 ≤ eval (bitPoint (bits S)) p ∧
      eval (bitPoint (bits S)) p < (r : ℤ)) :
    A.card ≤ r * p.totalDegree ∧ 2 ^ A.card ≤ p.support.card ^ r := by
  let F (i : ℕ) := p - C (i : ℤ)
  let z := ∏ i ∈ range r, (eval (bitPoint (bits ∅)) p - (i : ℤ))
  have hz : z ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have := mem_range.mp hi
    omega
  have he (S : Finset ι) (hS : S ⊆ A) :
      eval (bitPoint (bits S)) (∏ i ∈ range r, F i) = if S = ∅ then z else 0 := by
    simp only [map_prod, F, map_sub, eval_C]
    split_ifs with h
    · subst S
      rfl
    obtain ⟨hl, hu⟩ := hpos S hS (ne_empty_iff_nonempty.mp h)
    exact prod_eq_zero (mem_range.mpr
      (show (eval (bitPoint (bits S)) p).toNat < r by omega)) (by omega)
  have h0 : 0 ∈ p.support := by
    have hb : (bitPoint (bits (∅ : Finset ι)) : ι → ℤ) = 0 := by
      funext i
      simp [bits, Cslib.BitString.bitPoint]
    rw [hb, eval_zero, constantCoeff_eq] at hzero
    exact mem_support_iff.mpr (by omega)
  have hF (i : ℕ) : (F i).support.card ≤ p.support.card := by
    apply card_le_card
    refine (support_sub _ _ _).trans (union_subset Subset.rfl ?_)
    rw [support_C]
    split
    · exact empty_subset _
    · exact singleton_subset_iff.mpr h0
  have hprod (s : ℕ) : (∏ i ∈ range s, F i).support.card ≤ p.support.card ^ s := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [prod_range_succ, pow_succ]
      exact ((card_le_card (support_mul _ _)).trans card_add_le).trans (Nat.mul_le_mul ih (hF s))
  obtain ⟨hd, hs⟩ := spike_bounds hz he
  refine ⟨hd.trans ((totalDegree_finsetProd _ _).trans ?_), hs.trans (hprod r)⟩
  simpa only [card_range, smul_eq_mul] using
    (sum_le_card_nsmul (range r) (fun i => (F i).totalDegree) p.totalDegree
      (fun i _ => totalDegree_sub_C_le _ _))

end QGCT.BooleanSemantics
