module

public import QGCT.Quantum.Discrimination
public import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Positivity

/-!
# Even moments of signed sums of observables

A finite combinatorial proof valid for noncommuting operators. In the
expansion into words, flipping one bit cancels every word whose first
letter occurs only once. Otherwise remove that letter and one partner.
This gives a recurrence with at most (length - 1) choices of partner.
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

/-- The two real signs used to label the outcomes of a binary measurement. -/
def bitSign (b : Bool) : ℝ := if b then 1 else -1

private def wordWeight (w : Fin n → I) : ℝ :=
  |∑ d : I → Bool, ∏ k, bitSign (d (w k))|

private def allWeights (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ) : ℝ :=
  ∑ w : Fin n → I, wordWeight w

private lemma unmatched_zero (i : I) (w : Fin n → I) (h : ∀ k, w k ≠ i) :
    wordWeight (Fin.cons (α := fun _ => I) i w) = 0 := by
  let flip (d : I → Bool) := Function.update d i (!(d i))
  have hf : Function.Involutive flip := by
    intro d
    funext j
    by_cases hj : j = i
    · subst j
      simp [flip]
    · simp [flip, hj]
  let f (d : I → Bool) := bitSign (d i) * ∏ k, bitSign (d (w k))
  have he (d : I → Bool) : f (flip d) = -f d := by
    have hbit : bitSign (flip d i) = -bitSign (d i) := by
      simp only [flip, Function.update_self]
      cases d i <;> simp [bitSign]
    have hw (k : Fin n) : flip d (w k) = d (w k) := Function.update_of_ne (h k) _ _
    simp only [f, hbit, hw, neg_mul]
  have hs : (∑ d, f d) = -∑ d, f d := by
    calc
      _ = ∑ d, f (flip d) := (Equiv.sum_comp (hf.toPerm flip) f).symm
      _ = _ := by simp only [he, sum_neg_distrib]
  simp only [wordWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  exact abs_eq_zero.mpr (show ∑ d, f d = 0 by linarith)

theorem sum_bitSign_eq_zero (i : I) : (∑ d : I → Bool, bitSign (d i)) = 0 := by
  have h := unmatched_zero i (fun k : Fin 0 => k.elim0) (fun k => k.elim0)
  simpa [wordWeight, Fin.prod_univ_succ] using h

private lemma matched_weight (w : Fin (n + 1) → I) (p : Fin (n + 1)) :
    wordWeight (Fin.cons (α := fun _ => I) (w p) w) =
      wordWeight (Fin.removeNth (α := fun _ => I) p w) := by
  apply congrArg (fun z : ℝ => |z|)
  apply sum_congr rfl
  intro d _
  simp only [Fin.prod_univ_succ (n := n + 1), Fin.cons_zero, Fin.cons_succ]
  rw [Fin.prod_univ_succAbove _ p, ← mul_assoc]
  have h : bitSign (d (w p)) * bitSign (d (w p)) = 1 := by
    cases d (w p) <;> simp [bitSign]
  rw [h, one_mul]
  rfl

private lemma remove_partner (w : Fin (n + 1) → I) :
    (∑ i : I, wordWeight (Fin.cons (α := fun _ => I) i w)) ≤
      ∑ p, wordWeight (Fin.removeNth (α := fun _ => I) p w) := by
  let term (i : I) (p : Fin (n + 1)) :=
    if w p = i then wordWeight (Fin.removeNth (α := fun _ => I) p w) else 0
  have hnn (i : I) (p : Fin (n + 1)) : 0 ≤ term i p := by
    unfold term wordWeight
    split <;> first | exact abs_nonneg _ | exact le_rfl
  calc
    _ ≤ ∑ i, ∑ p, term i p := by
      refine sum_le_sum fun i _ => ?_
      by_cases he : ∃ p, w p = i
      · obtain ⟨p, rfl⟩ := he
        rw [matched_weight]
        apply le_trans _ (single_le_sum (s := univ) (f := term (w p))
          (fun k _ => hnn _ k) (mem_univ p))
        simp [term]
      · rw [unmatched_zero _ _ (not_exists.mp he)]
        exact sum_nonneg fun k _ => hnn _ k
    _ = _ := by rw [sum_comm]; simp [term]

private lemma weights_step (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ) :
    allWeights I (n + 2) ≤ (n + 1 : ℝ) * Fintype.card I * allWeights I n := by
  unfold allWeights
  rw [← (Fin.consEquiv (n := n + 1) (fun _ => I)).sum_comp, Fintype.sum_prod_type,
    sum_comm]
  apply le_trans (sum_le_sum (fun w _ => remove_partner w))
  rw [sum_comm]
  have h (p : Fin (n + 1)) :
      (∑ w : Fin (n + 1) → I, wordWeight (Fin.removeNth (α := fun _ => I) p w)) =
      Fintype.card I * ∑ w : Fin n → I, wordWeight w := by
    rw [← (Fin.insertNthEquiv (fun _ => I) p).sum_comp, Fintype.sum_prod_type]
    simp [Fin.insertNthEquiv]
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, mul_assoc]
  exact le_rfl

/-- Pair the factors 1, 3, ..., 2k-1 in reverse order. Each pair's
product is at most the square of their common arithmetic mean k. -/
private lemma odd_product_le (k : ℕ) : (∏ j ∈ range k, (2 * j + 1)) ≤ k ^ k := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = ∏ j ∈ range k, (2 * j + 1) * (2 * (k - 1 - j) + 1) := by
      rw [prod_mul_distrib, prod_range_reflect (fun i => 2 * i + 1), sq]
    _ ≤ ∏ _ ∈ range k, k ^ 2 := by
      refine prod_le_prod fun j hj => ?_
      have hjk := mem_range.mp hj
      have he : (↑(k - 1 - j) : ℝ) + j + 1 = k := by exact_mod_cast (show k - 1 - j + j + 1 = k by omega)
      apply Nat.cast_le (α := ℝ) |>.mp
      push_cast
      rw [← he]
      nlinarith [sq_nonneg ((j : ℝ) - ↑(k - 1 - j))]
    _ = _ := by rw [prod_const, card_range, ← pow_mul, mul_comm, pow_mul]

private lemma weights_odd_le (I : Type*) [Fintype I] [DecidableEq I] (k : ℕ) :
    allWeights I (2 * k) ≤ Fintype.card (I → Bool) *
      (↑(∏ j ∈ range k, (2 * j + 1)) : ℝ) * (Fintype.card I : ℝ) ^ k := by
  induction k with
  | zero => simp [allWeights, wordWeight]
  | succ k ih =>
    rw [Nat.mul_succ]
    refine (weights_step I (2 * k)).trans ?_
    apply le_trans (mul_le_mul_of_nonneg_left ih (by positivity))
    simp only [prod_range_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    exact le_of_eq (by ring)

private lemma weights_le (I : Type*) [Fintype I] [DecidableEq I] (k : ℕ) :
    allWeights I (2 * k) ≤ Fintype.card (I → Bool) * ((k : ℝ) * Fintype.card I) ^ k := by
  rw [mul_pow, ← mul_assoc]
  apply (weights_odd_le I k).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast odd_product_le k

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Signed sum of a family of linear operators on a common space. -/
def signedSum (A : I → Module.End ℂ H) (d : I → Bool) : Module.End ℂ H :=
  ∑ i, (bitSign (d i) : ℂ) • A i

omit [DecidableEq I] in
theorem signedSum_symmetric {A : I → Module.End ℂ H} (hA : ∀ i, (A i).IsSymmetric)
    (d : I → Bool) : (signedSum A d).IsSymmetric := by
  intro v w
  rw [signedSum, LinearMap.sum_apply, LinearMap.sum_apply, sum_inner, inner_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    hA i v w]

private def wordAction (A : I → Module.End ℂ H) (v : H) : (k : ℕ) → (Fin k → I) → H
  | 0, _ => v
  | k + 1, w => A (w 0) (wordAction A v k (fun p => w p.succ))

omit [Fintype I] [DecidableEq I] in
private lemma wordAction_le {A : I → Module.End ℂ H} (hA : ∀ i v, ‖A i v‖ ≤ ‖v‖)
    (v : H) (w : Fin n → I) : ‖wordAction A v n w‖ ≤ ‖v‖ := by
  induction n with
  | zero => exact le_rfl
  | succ k ih => exact (hA _ _).trans (ih _)

omit [DecidableEq I] in
private lemma signedSum_pow_apply (A : I → Module.End ℂ H) (v : H) (d : I → Bool) (k : ℕ) :
    (signedSum A d ^ k) v =
      ∑ w : Fin k → I, ((∏ p, bitSign (d (w p)) : ℝ) : ℂ) • wordAction A v k w := by
  induction k with
  | zero => simp [wordAction]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, signedSum, LinearMap.sum_apply,
      ← (Fin.consEquiv (n := k) (fun _ => I)).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, map_sum, smul_sum]
    refine sum_congr rfl fun w _ => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ, wordAction, smul_smul]

omit [Fintype I] [DecidableEq I] in
theorem prob_even_power {A : Module.End ℂ H} (hA : A.IsSymmetric) (k : ℕ) (v : H) :
    prob (A ^ (2 * k)) v = ‖(A ^ k) v‖ ^ 2 := by
  rw [prob, two_mul, pow_add, mul_apply_eq_comp, ← hA.pow k v _, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Even-moment bound averaged over all independent signs. The estimate is
dimension-free for a fixed test vector and does not require commutativity. -/
theorem signedSum_moment {A : I → Module.End ℂ H} (hA : ∀ i, (A i).IsSymmetric)
    (hbound : ∀ i v, ‖A i v‖ ≤ ‖v‖) (v : H) (k : ℕ) :
    (∑ d : I → Bool, ‖(signedSum A d ^ k) v‖ ^ 2) ≤
      Fintype.card (I → Bool) * ((k : ℝ) * Fintype.card I) ^ k * ‖v‖ ^ 2 := by
  simp_rw [← prob_even_power (signedSum_symmetric hA _), prob, signedSum_pow_apply,
    inner_sum, Complex.re_sum, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (weights_le I k) (sq_nonneg _))
  rw [allWeights, sum_mul]
  refine sum_le_sum fun w _ => ?_
  rw [← sum_mul, wordWeight]
  have hn : |(inner ℂ v (wordAction A v (2 * k) w)).re| ≤ ‖v‖ ^ 2 := by
    rw [sq]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (wordAction_le hbound v w) (norm_nonneg _)))
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)

end QGCT.Quantum
