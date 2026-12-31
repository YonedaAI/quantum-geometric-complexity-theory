module

public import QGCT.NameGrowth.Base
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Parity queries on finite families of supports

Each query selects a subset of the names used anywhere in the family.
The recorded sign is positive for an even intersection with the support
and negative for an odd one. Distinct supports agree on exactly half of
all queries.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical

namespace QGCT.NameGrowth

def alphabet (F : Finset (Finset ℕ)) : Finset ℕ := F.biUnion id

def paritySign (F : Finset (Finset ℕ)) (q : ↥(alphabet F) → Bool) (S : ↥F) : ℝ :=
  ∏ i : ↥(alphabet F), if i.val ∈ S.val ∧ q i = true then -1 else 1

theorem parity_formula (F : Finset (Finset ℕ)) (q : ↥(alphabet F) → Bool) (S : ↥F) :
    paritySign F q S =
      (-1 : ℝ) ^ (univ.filter fun i : ↥(alphabet F) => i.val ∈ S.val ∧ q i = true).card := by
  rw [paritySign, ← prod_filter, prod_const]

theorem parity_sq (F : Finset (Finset ℕ)) (q : ↥(alphabet F) → Bool) (S : ↥F) :
    paritySign F q S ^ 2 = 1 := by
  rw [parity_formula, ← pow_mul, mul_comm, pow_mul]
  norm_num

theorem parity_sign (F : Finset (Finset ℕ)) (q : ↥(alphabet F) → Bool) (S : ↥F) :
    paritySign F q S = 1 ∨ paritySign F q S = -1 :=
  sq_eq_one_iff.mp (parity_sq F q S)

/-- A name distinguishing the supports gives a zero factor after summation. -/
theorem parity_orthogonal (F : Finset (Finset ℕ)) (S T : ↥F) :
    ∑ q, paritySign F q S * paritySign F q T =
      if S = T then (Fintype.card (↥(alphabet F) → Bool) : ℝ) else 0 := by
  by_cases he : S = T
  · subst T
    simp only [ite_true, ← sq, parity_sq, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [ite_eq_right he]
  have diff : ∃ i : ↥(alphabet F), ¬(i.val ∈ S.val ↔ i.val ∈ T.val) := by
    by_contra! h
    apply he
    apply Subtype.ext
    ext v
    by_cases hv : v ∈ alphabet F
    · exact h ⟨v, hv⟩
    exact iff_of_false (fun hs => hv (mem_biUnion.mpr ⟨S.val, S.property, hs⟩))
      (fun ht => hv (mem_biUnion.mpr ⟨T.val, T.property, ht⟩))
  obtain ⟨i, hi⟩ := diff
  let f (j : ↥(alphabet F)) (b : Bool) : ℝ :=
    (if j.val ∈ S.val ∧ b = true then -1 else 1) *
      (if j.val ∈ T.val ∧ b = true then -1 else 1)
  have hf (q : ↥(alphabet F) → Bool) :
      paritySign F q S * paritySign F q T = ∏ j, f j (q j) := by
    rw [paritySign, paritySign, ← prod_mul_distrib]
  simp only [hf]
  rw [← Fintype.prod_sum (κ := fun _ => Bool) f]
  apply prod_eq_zero (mem_univ i)
  rw [Fintype.sum_bool]
  by_cases hs : i.val ∈ S.val <;> by_cases ht : i.val ∈ T.val <;>
    simp [f, hs, ht] at hi ⊢

theorem parity_balance (F : Finset (Finset ℕ)) (S T : ↥F) (hne : S ≠ T) :
    2 * (univ.filter fun q => paritySign F q S = paritySign F q T).card =
      Fintype.card (↥(alphabet F) → Bool) := by
  have h (q : ↥(alphabet F) → Bool) : paritySign F q S * paritySign F q T =
      2 * (if paritySign F q S = paritySign F q T then (1 : ℝ) else 0) - 1 := by
    rcases parity_sign F q S with hs | hs <;> rcases parity_sign F q T with ht | ht <;>
      norm_num [hs, ht]
  have hh := parity_orthogonal F S T
  simp only [ite_eq_right hne, h, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul,
    card_univ, mul_one] at hh
  exact_mod_cast sub_eq_zero.mp hh

/-- For any tuple length k with more bit strings than unordered pairs,
there are at most k distinct parity queries distinguishing all supports. -/
theorem parity_short (F : Finset (Finset ℕ)) (k : ℕ) (hk : F.card.choose 2 < 2 ^ k) :
    ∃ Q : Finset (↥(alphabet F) → Bool), Q.card ≤ k ∧
      ∀ S T : ↥F, (∀ q ∈ Q, paritySign F q S = paritySign F q T) → S = T := by
  let e := Fintype.equivFin ↥F
  let I := Fin (Fintype.card ↥F)
  let pairs := ((univ : Finset I) ×ˢ univ).filter fun p => p.1 < p.2
  have hp : pairs.card = F.card.choose 2 := by
    simp only [pairs, card_product_filter_lt, card_univ, I, Fintype.card_fin, Fintype.card_coe]
  let Ω := Fin k → ↥(alphabet F) → Bool
  let bad (p : I × I) : Finset Ω := Fintype.piFinset fun _ : Fin k =>
    univ.filter fun q => paritySign F q (e.symm p.1) = paritySign F q (e.symm p.2)
  have per (p : I × I) (h : p ∈ pairs) :
      2 ^ k * (bad p).card = Fintype.card Ω := by
    have hne : p.1 ≠ p.2 := ne_of_lt (mem_filter.mp h).2
    dsimp only [bad]
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, ← mul_pow,
      parity_balance F _ _ (e.symm.injective.ne hne)]
    simp only [Ω, Fintype.card_fun, Fintype.card_fin]
  have hu : (pairs.biUnion bad).card < (univ : Finset Ω).card := by
    rw [card_univ]
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2 ^ k))
    calc
      _ ≤ 2 ^ k * ∑ p ∈ pairs, (bad p).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = F.card.choose 2 * Fintype.card Ω := by
        rw [mul_sum, sum_congr rfl per, sum_const, smul_eq_mul, hp]
      _ < _ := Nat.mul_lt_mul_of_pos_right hk Fintype.card_pos
  obtain ⟨q, _, hq⟩ := exists_mem_notMem_of_card_lt_card hu
  have sep (S T : ↥F) (hst : e S < e T)
      (h : ∀ i, paritySign F (q i) S = paritySign F (q i) T) :
      False := by
    apply hq
    refine mem_biUnion.mpr ⟨(e S, e T), mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hst⟩,
      Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    simpa only [Equiv.symm_apply_apply] using h i
  refine ⟨univ.image q, card_image_le.trans_eq (by simp), ?_⟩
  intro S T hs
  have hh (i : Fin k) := hs (q i) (mem_image_of_mem q (mem_univ i))
  rcases lt_trichotomy (e S) (e T) with h | h | h
  · exact (sep S T h hh).elim
  · exact e.injective h
  · exact (sep T S h (fun i => (hh i).symm)).elim

theorem parity_separates (F : Finset (Finset ℕ)) :
    ∃ Q : Finset (↥(alphabet F) → Bool), Q.card ≤ 2 * F.card ∧
      ∀ S T : ↥F, (∀ q ∈ Q, paritySign F q S = paritySign F q T) → S = T := by
  apply parity_short
  rw [two_mul, pow_add, Nat.choose_two_right]
  have h : F.card < 2 ^ F.card := Nat.lt_two_pow_self
  exact (Nat.div_le_self _ _).trans_lt
    ((Nat.mul_le_mul h.le (Nat.sub_le _ _)).trans_lt (Nat.mul_lt_mul_of_pos_left h (by positivity)))

end QGCT.NameGrowth
