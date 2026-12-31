module

public import QGCT.Masking.Sparse
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# A single polynomial isolating each odd-weight translation orbit

At a queried displacement v, divide its positive pair count by two.
Multiply factors excluding every smaller possible multiplicity, and
normalize each factor at the target. The sum of the resulting degrees
is the number of unordered pairs in the minority color class. One
polynomial works simultaneously against the entire fixed-weight cost
class below either complexity threshold.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open MvPolynomial QGCT.Moments QGCT.Batch

variable {n : ℕ} {f g : BooleanFunction n}

theorem query_ne_origin {v : BitString n} (h : v ∈ pairQueries f) : v ≠ origin n :=
  ((mem_differences _ _).mp h).1

def multiplicity (f : BooleanFunction n) (v : BitString n) : ℕ :=
  pairCount (minority f) v / 2

theorem twice_multiplicity (f : BooleanFunction n) {v : BitString n} (hv : v ≠ origin n) :
    2 * multiplicity f v = pairCount (minority f) v :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (pairCount_even _ hv))

theorem multiplicity_sum (f : BooleanFunction n) :
    ∑ v : pairQueries f, multiplicity f v =
      (min (Phase.count f) (2^n - Phase.count f)).choose 2 := by
  rw [← minority_count,Nat.choose_two_right,← differences_sum]
  change _ = (∑ v ∈ pairQueries f, pairCount (minority f) v) / 2
  conv_rhs => rw [← sum_coe_sort]
  have he : ∑ v : pairQueries f, pairCount (minority f) v =
      2 * ∑ v : pairQueries f, multiplicity f v := by
    rw [mul_sum]
    exact sum_congr rfl fun v _ => (twice_multiplicity f (query_ne_origin v.property)).symm
  rw [he,Nat.mul_div_cancel_left _ (by decide)]

def pairLevel (f : BooleanFunction n) (j : ℕ) : ℝ :=
  (2 : ℝ)^n - 4*Phase.count (minority f) + 8*j

theorem pairLevel_lt (f : BooleanFunction n) {i j : ℕ} :
    pairLevel f i < pairLevel f j ↔ i < j := by
  simp [pairLevel]

theorem measured_level (f : BooleanFunction n) {v : BitString n} (hv : v ≠ origin n) :
    pairMeasurement f v = pairLevel f (multiplicity f v) := by
  rw [← pairMeasurement_minor,pairMeasurement_eq,pairLevel,← twice_multiplicity f hv]
  push_cast
  ring

/-- Coordinates of a candidate on the target's sparse query set. -/
def queryVector (f g : BooleanFunction n) (v : pairQueries f) : ℝ :=
  pairMeasurement g v

def orbitPolynomial (f : BooleanFunction n) : MvPolynomial (pairQueries f) ℝ :=
  ∏ v : pairQueries f, ∏ j ∈ range (multiplicity f v),
    (X v - C (pairLevel f j)) * C ((pairMeasurement f v - pairLevel f j)⁻¹)

theorem orbitPolynomial_degree (f : BooleanFunction n) :
    (orbitPolynomial f).totalDegree ≤
      (min (Phase.count f) (2^n - Phase.count f)).choose 2 := by
  rw [← multiplicity_sum]
  apply (totalDegree_finsetProd _ _).trans
  apply sum_le_sum
  intro v _
  apply (totalDegree_finsetProd _ _).trans
  refine le_trans (b := ∑ _ ∈ range (multiplicity f v), (1:ℕ)) (sum_le_sum ?_) (by simp)
  intro j _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,add_zero]
  exact (totalDegree_sub_C_le _ _).trans (totalDegree_X v).le

theorem orbitPolynomial_self (f : BooleanFunction n) :
    eval (queryVector f f) (orbitPolynomial f) = 1 := by
  rw [orbitPolynomial,map_prod]
  apply prod_eq_one
  intro v _
  rw [map_prod]
  apply prod_eq_one
  intro j hj
  have he := (pairLevel_lt f).mpr (mem_range.mp hj)
  rw [← measured_level f (query_ne_origin v.property)] at he
  rw [map_mul,map_sub,eval_X,eval_C,eval_C,queryVector]
  exact mul_inv_cancel₀ (sub_ne_zero.mpr he.ne')

theorem orbitPolynomial_zero (ho : Odd (Phase.count f)) (hw : Phase.count f = Phase.count g)
    (hn : ¬ IsTranslate f g) : eval (queryVector f g) (orbitPolynomial f) = 0 := by
  have he : ¬ ClosePairs f g := mt (sparse_translation_iff ho hw).mp hn
  unfold ClosePairs at he
  push Not at he
  obtain ⟨v,hv,hl⟩ := he
  have hv' := query_ne_origin hv
  have hh : pairMeasurement g v < pairMeasurement f v := by linarith only [hl]
  have hm : Phase.count (minority f) = Phase.count (minority g) := by
    rw [minority_count,minority_count,hw]
  have hk : pairLevel g = pairLevel f := by funext; simp [pairLevel,hm]
  rw [measured_level g hv',measured_level f hv',hk,pairLevel_lt] at hh
  rw [orbitPolynomial,map_prod]
  apply prod_eq_zero (mem_univ (⟨v,hv⟩ : pairQueries f))
  rw [map_prod]
  apply prod_eq_zero (mem_range.mpr hh)
  simp [queryVector,measured_level g hv',hk]

theorem orbitPolynomial_one (ht : IsTranslate f g) :
    eval (queryVector f g) (orbitPolynomial f) = 1 := by
  have he : queryVector f g = queryVector f f := by
    funext v
    exact (ht.symm.sample 2).agreement 2 le_rfl _
  rw [he,orbitPolynomial_self]

/-- A separator on the fixed-weight slice. It uses exactly the
displacement variables in the target's query set. -/
theorem sparse_separator (ho : Odd (Phase.count f)) :
    ∃ P : MvPolynomial (pairQueries f) ℝ,
      P.totalDegree ≤ (min (Phase.count f) (2^n - Phase.count f)).choose 2 ∧
      eval (queryVector f f) P = 1 ∧ ∀ g : BooleanFunction n, Phase.count g = Phase.count f →
        size g + n < size f ∨ maximumPrice {g} + n < maximumPrice {f} →
          eval (queryVector f g) P = 0 := by
  refine ⟨orbitPolynomial f,orbitPolynomial_degree f,orbitPolynomial_self f,?_⟩
  intro g hw hc
  apply orbitPolynomial_zero ho hw.symm
  intro ht
  exact hc.elim ht.size_le.not_gt ht.price_le.not_gt

end QGCT.Masking
